"""Enumerate geometric vertex-transitive extensions over all stabilizers.

Compile stabilizer_search.cpp with C++17 and assertions, then supply its path.
Use --case 0, 1 or 2 and --subgroup N for one marked action. --emit streams
canonical endpoint choices. Conjugate subgroups are emitted only at their first representative.
"""
import argparse
import subprocess
from collections import Counter
from hashlib import sha256
from copy import copy
from itertools import combinations, permutations
from pathlib import Path

from cell_face_compatibility import TYPES, polygon_structure
from extension_pairings import edge_options, pairings
from global_link_gluing import apply, chart_at, frame, inverse_lorentz, lift, multiply, verify
from link_flag_transport import Flags
from octant_regluings import regluings
from waterman_link_certificate import dot

HISTS = ((21,3,0,3,3), (18,6,1,4,1), (15,9,3,3,0))
TAGS = sorted({t for values in TYPES for t in permutations(values)})


def subgroup_list(group):
    """Try every subset of the at most six exact spatial permutations."""
    identity = tuple(range(len(group[0])))
    proper = sorted(set(group) - {identity})
    result = []
    for size in range(len(proper)+1):
        for subset in combinations(proper, size):
            h = frozenset((identity, *subset))
            if all(tuple(a[i] for i in b) in h for a in h for b in h):
                result.append(h)
    return sorted(result, key=lambda h: (-len(h), sorted(h)))


def restrict(fl, group):
    f = copy(fl)
    f.group = sorted(group)
    f.orbits = {}
    f.reps = []
    for i,t in enumerate(f.ff):
        if i in f.orbits:
            continue
        orbit = {f.index[tuple(g[v] for v in t)] for g in group}
        assert len(orbit) == len(group) and orbit.isdisjoint(f.orbits)
        f.orbits.update(dict.fromkeys(orbit, len(f.reps)))
        f.reps.append(i)
    return f


def products(fl, flag):
    return tuple(dot(fl.verts[a], fl.verts[b]) for a,b in combinations(flag,2))


def model_tables(fl):
    """Actual solid-boundary flags with endpoint, edge and face involutions."""
    result = []
    for shape in TYPES:
        t = next(t for t in fl.ff if products(fl,t) == shape)
        size, _, walks = polygon_structure([fl.verts[i] for i in t],shape,False)
        flags = sorted(f for walk in walks for f in walk)
        assert len(set(flags)) == len(flags) == 6*size
        indices = {f:i for i,f in enumerate(flags)}
        next_flag = {x:y for walk in walks for x,y in zip(walk,walk[1:]+walk[:1])}
        side = dict(zip(combinations(range(3),2),shape))
        rows = []
        for x,i,j in flags:
            k = 3-i-j
            y,a,b = next_flag[x,i,j]
            tag = tuple(side[tuple(sorted(pair))] for pair in combinations((i,j,k),2))
            rows.append((TAGS.index(tag), indices[y,b,a], indices[x,j,i], indices[x,i,k]))
        assert all(rows[row[j]][j] == i for i,row in enumerate(rows) for j in (1,2,3))
        result.append(rows)
    return result


def check_physical_charts(fl):
    """Check every colored identification, including those later discarded."""
    identity = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))
    count = 0
    for maps in fl.matches.values():
        for chart in maps:
            source = next(iter(chart))
            first = fl.ff[source]
            second = fl.ff[chart[source]]
            d = frame(tuple(fl.verts[i] for i in first),tuple(fl.verts[i] for i in second))
            assert multiply(d,tuple(zip(*d))) == identity
            changes = {i:j for x,y in chart.items() for i,j in zip(fl.ff[x],fl.ff[y])}
            assert all(changes[i] == j for x,y in chart.items() for i,j in zip(fl.ff[x],fl.ff[y]))
            assert all(apply(d,fl.verts[i]) == fl.verts[j] for i,j in changes.items())
            count += 1
    return count


def input_tables(fl, supergroups, models, full, conjugate):
    choices = edge_options(fl)
    blocks = sorted(tuple(sorted(b)) for b in choices)
    block = {x:i for i,b in enumerate(blocks) for x in b}
    options = sorted(set().union(*map(set,choices.values())))
    n = len(fl.reps)
    rows = [(n,len(blocks),len(options)), [block[x] for x in range(n)]]
    rows.extend([fl.orbits[s[r]] for r in fl.reps] for s in (fl.s1,fl.s2,fl.s3))
    rows.extend(([fl.p[r] for r in fl.reps],
                 [TAGS.index(products(fl,fl.ff[r])) for r in fl.reps]))
    rows.extend([len(o), *(v for pair in o for v in pair)] for o in options)
    rows.append([len(supergroups)])
    rows.extend([larger.orbits[r] for r in fl.reps] for larger in supergroups)
    for table in models:
        rows.append([len(table)])
        rows.extend(table)
    # Unique full-link frame change mapping one physical ordered flag to another.
    action = [[full.index[tuple(g[v] for v in t)] for t in full.ff] for g in full.group]
    destinations = [{a[r]:k for k,a in enumerate(action)} for r in fl.reps]
    rows.append([len(fl.group)])
    rows.extend([d.get(r,-1) for r in fl.reps] for d in destinations)
    rows.append([len(action)])
    base = [full.by_edge[u][0] for u in range(30)]
    for a in action:
        rows.append([y for f in base for y in (fl.orbits[f],fl.orbits[a[f]])])
    # Frame normalization acts simultaneously on all local blocks and options.
    perms = {tuple(fl.orbits[a[r]] for r in fl.reps)
             for a,h in zip(action,conjugate) if h == frozenset(fl.group)}
    rows.append([len(perms)])
    option_index = {o:i for i,o in enumerate(options)}
    for perm in sorted(perms):
        inverse_blocks = [-1]*len(blocks)
        for b,flags in enumerate(blocks):
            inverse_blocks[block[perm[flags[0]]]] = b
        assert min(inverse_blocks) >= 0
        rows.append(inverse_blocks)
        rows.append([option_index[tuple(sorted((perm[x],perm[y]) for x,y in o))] for o in options])
    data = '\n'.join(' '.join(map(str,row)) for row in rows) + '\n'
    return data, options


def verify_code(hist, faces, fl, full, options, values):
    blocks = sorted(tuple(sorted(b)) for b in edge_options(fl))
    assert len(values) == len(blocks) and all(0 <= v < len(options) for v in values)
    relation = {}
    for flags,index in zip(blocks,values):
        pairs = dict(options[index])
        assert set(flags) <= pairs.keys()
        for a,b in pairs.items():
            assert relation.setdefault(a,b) == b
    assert len(relation) == len(fl.reps) and all(relation[b] == a for a,b in relation.items())
    swaps = tuple(sorted((a,b) for a,b in relation.items() if a < b))
    counts, _, order = verify(hist,faces,transpositions=swaps,flags=fl)
    assert counts == {4:8,12:24,24:24} and order == len(fl.group)
    # Direct Lorentz-matrix version of the independent frame-continuation test.
    # This is inexpensive for individual witnesses and has no orbit-table lookup.
    src = [fl.verts[i] for i in fl.ff[0]]
    matrices = {lift(frame(src,[fl.verts[g[i]] for i in fl.ff[0]])):g for g in full.group}
    actions = [chart_at(fl,u,relation)[0] for u in range(len(fl.verts))]
    inverses = [inverse_lorentz(a) for a in actions]
    next_frames = {k:{multiply(inverses[g[u]],multiply(k,a)) for u,a in enumerate(actions)}
                   for k,g in matrices.items()}
    alive = set(matrices)
    while True:
        remaining = {k for k in alive if next_frames[k] <= alive}
        if remaining == alive:
            break
        alive = remaining
    return len(alive)



def compute(executable, case, subgroup=None, emit=False):
    hist = HISTS[case]
    faces = regluings()[hist][0]
    fl = Flags(faces)
    groups = subgroup_list(fl.group)
    if subgroup is not None and subgroup not in range(len(groups)):
        raise ValueError('unknown subgroup for this case')
    variants = [restrict(fl,h) for h in groups]
    models = model_tables(fl)
    print(hist, 'physical fan charts:', check_physical_charts(fl), flush=True)
    totals = Counter()
    canonical_totals = Counter()
    conjugates = []
    for h in groups:
        family = []
        for g in fl.group:
            inverse = {v:i for i,v in enumerate(g)}
            family.append(frozenset(tuple(g[a[inverse[i]]] for i in range(len(g))) for a in h))
        conjugates.append(family)
    result = []
    manifest = sha256()
    for i,(h,f) in enumerate(zip(groups,variants)):
        if subgroup is not None and i != subgroup:
            continue
        supers = [v for g,v in zip(groups,variants) if h < g]
        data, options = input_tables(f,supers,models,fl,conjugates[i])
        first_conjugate = i == min(groups.index(l) for l in conjugates[i])
        args = [executable, '--emit'] if first_conjugate else [executable]
        output = subprocess.run(args,input=data,text=True,capture_output=True,check=True).stdout
        first = True
        for line in output.splitlines():
            key, *rest = line.split()
            values = tuple(map(int,rest))
            if key == 'counts':
                nodes, raw, passed, essential, canonical = values
                assert raw == passed and 0 <= essential <= passed
                if len(h) > 1:
                    alternate = pairings(f)
                    assert len(set(alternate)) == len(alternate) == raw
                result.append((len(h),raw,essential,canonical))
                if first_conjugate:
                    canonical_totals[len(h)] += canonical
                totals[len(h)] += essential
                print('subgroup',i,'order',len(h),'nodes',nodes,'pairings',raw,
                      'cell-certified',passed,'essential',essential,'normalizer classes',canonical,flush=True)
            else:
                assert key == 'witness'
                if first_conjugate:
                    record = ' '.join(map(str,('witness',case,i,*values)))
                    manifest.update((record+'\n').encode('ascii'))
                    if emit:
                        print(record)
                if first:
                    assert verify_code(hist,faces,f,fl,options,values) == len(h)
                first = False
    if subgroup is None:
        counts = {}
        for order,n in sorted(totals.items()):
            quotient, remainder = divmod(order*n, len(fl.group))
            assert not remainder
            counts[order] = quotient
        expected = ({1:3032,2:15,3:4,6:2}, {1:3682,2:58,4:4}, {1:3421,2:17,3:3,6:2})
        assert counts == dict(canonical_totals) == expected[case]
        print('Canonical witness SHA-256:',manifest.hexdigest(),flush=True)
        print('Isometry classes by full vertex stabilizer order:', counts,
              'total',sum(counts.values()),flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable',type=Path,nargs='?')
    parser.add_argument('--verify-code',type=int,nargs='+',metavar='INT')
    parser.add_argument('--case',type=int,choices=range(3))
    parser.add_argument('--subgroup',type=int)
    parser.add_argument('--emit',action='store_true')
    args = parser.parse_args()
    if not __debug__:
        parser.error('run with assertions enabled')
    if args.verify_code:
        if len(args.verify_code) < 3 or args.verify_code[0] not in range(3):
            parser.error('a witness begins with a case and subgroup, followed by block options')
        case, group, *values = args.verify_code
        hist = HISTS[case]
        faces = regluings()[hist][0]
        full = Flags(faces)
        subgroups = subgroup_list(full.group)
        if group not in range(len(subgroups)):
            parser.error('unknown subgroup for this case')
        fl = restrict(full,subgroups[group])
        options = sorted(set().union(*map(set,edge_options(fl).values())))
        order = verify_code(hist,faces,fl,full,options,values)
        print('Verified Lorentz gluing and exact corner stars. Full vertex stabilizer order:',order)
        return
    if args.executable is None:
        parser.error('supply the compiled solver or use --verify-code')
    if (args.subgroup is not None or args.emit) and args.case is None:
        parser.error('select one --case for a subgroup or marked output')
    cases = range(3) if args.case is None else [args.case]
    for case in cases:
        compute(str(args.executable.resolve()),case,args.subgroup,args.emit)


if __name__ == '__main__':
    main()
