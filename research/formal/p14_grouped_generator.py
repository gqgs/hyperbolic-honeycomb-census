"""Generate shared Horn rules and grouped row-exclusion certificates for original p1_4 fibers."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import zlib

from p14_direct_anchor import proof
from p14_direct_subtrees import PRE, pages, packlists, scan, source_refs, visit
from p25_original_check import joined

HERE = Path(__file__).resolve().parent
FIBERS = [(3, 413), (1, 413), (2, 410), (3, 411), (1, 411)]
BASE = "GroupedP14"
OPEN = "open DirectGeometry TrivialMask TrivialChain.p1_4 BitRup BitRup.Lanes"
LEGACY = [(2, 409), (1, 409), (3, 409)]


def read_branch(cache, data, tree, pair):
    i, j = pair
    name = cache / f"{i}-{j}.json.z"
    sub = visit(tree, pair)
    if not name.is_file():
        doc = proof(data[sub[0]:sub[1]], (1 << i) | (1 << j))
        encoded = zlib.compress(json.dumps(doc, separators=(",", ":")).encode(), 1)
        tmp = name.with_suffix(".tmp")
        tmp.write_bytes(encoded)
        tmp.replace(name)
    doc = json.loads(zlib.decompress(name.read_bytes()))
    if len(doc["nodes"]) != sub[3] or doc["nodes"][-1][1] != sub[2]:
        raise ValueError(f"row tree size or mass mismatch at {pair}")
    return doc


class Package:
    def __init__(self, folder, prefix, opens=""):
        self.folder = folder
        self.prefix = prefix
        self.opens = opens
        self.order = []
        self.times = {}

    def put(self, suffix, imports, lines):
        name = self.prefix + suffix
        lines = [*("import " + m for m in imports), "namespace Census." + self.prefix,
                 OPEN, *([self.opens] if self.opens else []), *PRE, *lines,
                 "end Census." + self.prefix, ""]
        path = self.folder / (name + ".lean")
        src = "\n".join(lines).encode()
        if not path.exists() or path.read_bytes() != src:
            path.write_bytes(src)
        self.order.append(name)
        return name

    def fields(self, suffix, imports, numbers, lists, extra):
        deps = list(imports)
        body = []
        def shard(key, lines):
            deps.append(self.put(suffix + key, imports, lines))
        for key, values in numbers:
            pages(body, key, values, shard)
        for key, values in lists:
            packlists(body, key, values, shard)
        return self.put(suffix, deps, body + extra)

    def tests(self, tag, imports, test, n, block, batch):
        if n < 1:
            raise ValueError("empty test schedule")
        terms = [(i, min(block, n-i), f"{tag}At{i}") for i in range(0, n, block)]
        deps = []
        for k in range(0, len(terms), batch):
            terms_ = terms[k:k+batch]
            deps.append(self.put(tag + str(terms_[0][0]), imports, [
                f"theorem {label} : segment {test} {i} {c} = true := by decide +kernel"
                for i, c, label in terms_]))
        # Join sixteen checked pages at a time for the larger fibers.
        if self.prefix not in {BASE, "GroupedP14I3J413"} and len(terms) > 4000:
            bands, band_deps = [], []
            width = 16 * batch
            for k in range(0, len(terms), width):
                part = terms[k:k+width]
                start = part[0][0]
                count = sum(length for _, length, _ in part)
                band_name = tag + "Band" + str(start)
                body, root = joined(test, part, band_name + "Span")
                body.append(f"theorem {band_name} : segment {test} {start} {count} = true := {root}")
                band_deps.append(self.put(band_name, deps[k//batch:k//batch+16], body))
                bands.append((start, count, band_name))
            deps, terms = band_deps, bands
        lines, root = joined(test, terms, tag + "Span")
        lines.append(f"theorem {tag}All : segment {test} 0 {n} = true := {root}")
        return self.put(tag + "All", deps, lines)


def legacy_index(cache, data, tree):
    base = {}
    offset = 0
    for pair, expected in zip(LEGACY, [10127, 10292, 8625], strict=True):
        facts = read_branch(cache, data, tree, pair)["facts"]
        if len(facts) != expected:
            raise ValueError("legacy dictionary size changed")
        for j, (a, b, _) in enumerate(facts):
            base.setdefault((a, b), offset + j)
        offset += len(facts)
    return base, offset


def collect(cache, data, tree, fibers):
    index, facts, maps = {}, [], {}
    for pair in fibers:
        ids = []
        for a, b, h in read_branch(cache, data, tree, pair)["facts"]:
            key = a, b
            if key not in index:
                if h[0] == "d":
                    h = ["d", [ids[k] for k in h[1]]]
                index[key] = len(facts)
                facts.append([a, b, h])
            ids.append(index[key])
        maps[pair] = ids
    return facts, maps


def fact_package(pkg, facts, old, limit, packet):
    deps = ["GroupedRowTree", "trivial_search_p1_4", "TrivialMaskTables", "BitRupLanes"]
    n = len(facts)
    db = pkg.fields("Rules", deps,
        [("need", [r[0] for r in facts]), ("extra", [r[1].bit_length() for r in facts])], [], [
        "def db (j : Nat) : Rule := let a := extra j; ⟨need j, if a=0 then 0 else 2^(a-1)⟩",
        f"def limit : Nat := {n}"])
    original = source_refs(facts, packet, 67557)
    prior = [old.get((a,b),limit) for a,b,_ in facts]
    tag, x, y, z, trail = [], [], [], [], []
    for k, (_, _, w) in enumerate(facts):
        if prior[k] < limit or original[k] < 67557:
            w = ["d", []]
        typ = w[0]
        if typ == "c": fields = (0, w[1], w[2], w[3], [])
        elif typ == "h": fields = (1, w[1], w[3], 0 if w[4] is None else w[4]+1, w[2])
        else: fields = (2, 0, 0, 0, w[1])
        for out, val in zip((tag,x,y,z,trail),fields,strict=True):
            out.append(val)
    checks = pkg.fields("RuleEvidence", [db, "P14GroupedLegacy", "P14UpperOriginal"],
        [("prior",prior),("sourceId",original),("kind",tag),("arg0",x),("arg1",y),("arg2",z)],
        [("args",trail)], [
        "def evidence (i : Nat) : Proof := match kind i with",
        "  | 0 => .clash (arg0 i) (arg1 i) (arg2 i)",
        "  | 1 => .walk ⟨arg0 i,args i,arg1 i⟩ (if arg2 i=0 then none else some (arg2 i-1))",
        "  | _ => .derive (args i)",
        "def fresh (i : Nat) := DirectTreeSource.ok p1_4 index P14UpperChunks.original 67557 sourceId db evidence i",
        f"def ruleCheck := DirectTreeReuse.test P14GroupedLegacy.bank {limit} prior db fresh"])
    top = pkg.tests("RuleChecks", [checks], "ruleCheck", n, 8, 12)
    pkg.put("RuleSound", [top], [
        "theorem rules : ∀ j < limit, Valid p1_4 (db j) := DirectTreeReuse.rules P14GroupedLegacy.sound",
        "  (DirectTreeReuse.fallback cleanOptions indexed P14UpperChunks.original_valid)",
        f"  (fun j h => segment_at ruleCheck {n} j RuleChecksAll h)", "#print axioms rules"])
    return db


def exclusions(doc, rows, translate):
    facts = doc["facts"]
    cores = {}
    rejected = []
    for m, total, r, edges in doc["nodes"]:
        omits = {}
        for i, (child, tape) in zip(rows[r] if r<len(rows) else [], edges, strict=True):
            if child:
                continue
            last = tape[-1]
            need, add, _ = facts[last]
            if add: raise ValueError("failed tape has no final contradiction")
            witness = [translate[last]]
            for k in reversed(tape[:-1]):
                a,b,_ = facts[k]
                if b & need:
                    need = (need & ~b) | a
                    witness.append(translate[k])
            if need & ~(m | (1<<i)):
                raise ValueError("ungrounded failed tape")
            witness.reverse()
            prev = cores.get(need)
            if prev is None or (len(witness),witness)<(len(prev),prev):
                cores[need] = witness
            omits[i] = need
        rejected.append(omits)
    # Erase subsumed nogoods before constructing exclusion groups. These
    # candidates need no solver assumption; each retained tape is checked.
    canon = {}
    for c in sorted(cores, key=lambda x:(x.bit_count(),len(cores[x]),x)):
        best = c
        if c.bit_count() <= 11:
            a = (c-1)&c
            while a:
                if a in canon:
                    v = canon[a]
                    if (v.bit_count(),len(cores[v]),v)<(best.bit_count(),len(cores[best]),best):
                        best = v
                a = (a-1)&c
        canon[c] = best
    keys = defaultdict(dict)
    for by in rejected:
        for i,c in by.items():
            c = canon[c];by[i] = c & ~(1<<i)
            base = by[i]
            prev = keys[base].get(i)
            if prev is None or len(cores[c]) < len(prev):
                keys[base][i] = cores[c]
    seeds = sorted(keys)
    code = {v:k for k,v in enumerate(seeds)}
    bits = {v:sum(1<<i for i in keys[v]) for v in seeds}
    def choose(by):
        work = sum(1<<i for i in by)
        possible = sorted(set(by.values()))
        picked = []; banned = 0
        while work:
            a = max(possible, key=lambda a:(bits[a]&work).bit_count())
            if not work&bits[a]: raise ValueError("uncovered rejection")
            picked.append(code[a]); banned |= bits[a]; work &= ~bits[a]
        return banned, picked
    nodes = []
    live_count = 0
    for (m,n,r,edges),by in zip(doc["nodes"],rejected,strict=True):
        blocked, refs = choose(by)
        positive = []
        for opt, (child,tape) in zip(rows[r] if r<len(rows) else [],edges,strict=True):
            if blocked>>opt&1:
                if child and doc["nodes"][child-1][1]: raise ValueError("excluded a positive subtree")
            else:
                if not child: raise ValueError("missing exclusion")
                positive.append((child,[translate[k] for k in tape]))
        nodes.append((m,n,r,positive,refs))
        live_count += len(positive)
    # Discard zero subtrees whose incoming original option has already
    # been removed by a certified exclusion group.
    used={len(nodes)}; new=[]
    for j in range(len(nodes),0,-1):
        if j in used: used.update(k for k,_ in nodes[j-1][3])
    renum={v:k for k,v in enumerate(sorted(used),1)}
    for j in sorted(used):
        m,n,r,edges,refs=nodes[j-1]
        new.append((m,n,r,[(renum[k],t) for k,t in edges],refs))
    keep=sorted({g for node in new for g in node[4]})
    gmap={g:k for k,g in enumerate(keep)}
    groups=[(seeds[g],bits[seeds[g]],sorted(keys[seeds[g]].items())) for g in keep]
    new=[(m,n,r,edges,[gmap[g] for g in refs]) for m,n,r,edges,refs in new]
    return groups,new,[translate[k] for k in doc["root"]]


def offsets(lists):
    data=[0]
    for row in lists: data.append(data[-1]+len(row))
    return data


def fiber_package(pkg, db, rows, pair, doc, translate):
    groups, nodes, root_tape = exclusions(doc, rows, translate)
    ng=len(groups); nn=len(nodes)
    omits=[e for _,_,es in groups for e in es]
    groupmod=pkg.fields("GroupData", [db], [
        ("require", [m for m,_,_ in groups]), ("forbid", [b for _,b,_ in groups]),
        ("groupBase",offsets([es for _,_,es in groups])), ("opt",[i for i,_ in omits])],
        [("hints",[t for _,t in omits])], [
        "def group (i : Nat) : GroupedRowTree.Exclusion := ⟨require i,forbid i⟩",
        "def omissionAt (j : Nat) : GroupedRowTree.Omission := (opt j, hints j)",
        "def groupCheck (i : Nat) := let a:=groupBase i; GroupedRowTree.exclusionCheck db limit (group i)",
        "  ((List.range (groupBase (i+1)-a)).map (fun j => omissionAt (a+j)))"])
    gr=pkg.tests("GroupChecks",[groupmod],"groupCheck",ng,2,16)
    allnodes=[(0,0,0,[],[]),*nodes]; edges=[e for node in allnodes for e in node[3]]
    vals = [sum(1<<i for i in set(row)) for row in rows]
    lit = lambda a: "["+",".join(map(str,a))+"]"
    nodemod=pkg.fields("NodeData",[groupmod],[
        ("req",[node[0] for node in allnodes]),("total",[node[1] for node in allnodes]),
        ("rowId",[node[2] for node in allnodes]),("edgeBase",offsets([node[3] for node in allnodes])),
        ("child",[k for k,_ in edges])],
        [("tape",[t for _,t in edges]),("claimed",[node[4] for node in allnodes])],[
        "def node (i : Nat) : Node := let a:=edgeBase i; ⟨req i,total i,rowId i,",
        "  (List.range (edgeBase (i+1)-a)).map (fun k => ⟨child (a+k),tape (a+k)⟩)⟩",
        f"def rows : List Nat := {lit(vals)}",
        "theorem rowEq : rows = p1_4.rows.map mask := by decide +kernel",
        f"def d : GroupedRowTree.Data := ⟨⟨rows,node,db,limit⟩,group,{ng},claimed⟩",
        "def nodeCheck (j : Nat) := GroupedRowTree.ok p1_4 d (j+1)"])
    nt=pkg.tests("NodeChecks",[nodemod],"nodeCheck",nn,1,24)
    m, n, _, _, _=nodes[-1];a,b=pair; seed=(1<<a)|(1<<b)
    body=[f"theorem groups : ∀ j < {ng}, GroupedRowTree.Sound p1_4 (group j) := fun j hj =>",
          f"  GroupedRowTree.exclusion_sound rules (segment_at groupCheck {ng} j GroupChecksAll hj)",
          f"theorem upper : count p1_4 {seed} ≤ {n} := by",
          f"  have pass (j : Nat) (lo : 0<j) (hi : j≤{nn}) : GroupedRowTree.ok p1_4 d j=true := by",
          f"    have got := segment_at nodeCheck {nn} (j-1) NodeChecksAll (by omega)",
          "    simpa only [nodeCheck,Nat.sub_add_cancel lo] using got",
          f"  have out := @GroupedRowTree.bound p1_4 d good_p1_4 rowEq rules groups {nn} pass {nn} (by decide) (by decide)",
          f"  rw [show (d.node {nn}).m={m} from by decide +kernel,show (d.node {nn}).total={n} from by decide +kernel] at out"]
    if m!=seed:
        tail=lit(root_tape)
        body.append(f"  rw [execute_eq rules {seed} {tail} (show execute db limit {seed} {tail}=some {m} from by decide +kernel) (by decide +kernel)]")
    pkg.put("Upper",[BASE+"RuleSound",gr,nt],body+["  exact out","#print axioms upper"])
    return dict(groups=ng,exclusions=len(omits),nodes=nn,edges=len(edges),total=n,
                originalNodes=len(doc["nodes"]),groupUses=sum(len(z[4]) for z in nodes))


def generate(out,packet,fibers):
    out.mkdir(parents=True,exist_ok=True);cache=out/"cache";cache.mkdir(exist_ok=True)
    data,rows,tree=scan()
    legacy,limit=legacy_index(cache,data,tree)
    facts,trans=collect(cache,data,tree,fibers)
    shared=Package(out,BASE)
    db=fact_package(shared,facts,legacy,limit,packet)
    order=shared.order.copy()
    stats={}
    for i,j in fibers:
        pkg=Package(out,f"GroupedP14I{i}J{j}","open GroupedP14")
        stats[f"{i},{j}"]=fiber_package(pkg,db,rows,(i,j),read_branch(cache,data,tree,(i,j)),trans[i,j])
        order.extend(pkg.order)
    (out/"modules.json").write_text(json.dumps(order))
    sources="".join(f"{sha256((out/(m+'.lean')).read_bytes()).hexdigest()}  {m}.lean\n" for m in sorted(order))
    (out/"sources.sha256").write_text(sources)
    print(json.dumps(dict(fibers=stats,rules=len(facts),sources=len(order),digest=sha256(sources.encode()).hexdigest()),sort_keys=True),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work",type=Path)
    parser.add_argument("original_packet",type=Path)
    args=parser.parse_args()
    generate(args.work.resolve(),args.original_packet.resolve(),FIBERS)
