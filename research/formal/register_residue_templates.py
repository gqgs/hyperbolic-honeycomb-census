"""Develop geometric residue templates once, then test every archive component.

The seven gauges use an ordered triple of link rays, so the matrix at a
transition depends on source type, rank and destination type.  A map from a
complete developed template to the target state graph must preserve all
three ranks, including every loop, as well as all seven observations.
"""
import argparse
from collections import defaultdict
import hashlib
import lzma
import os
from pathlib import Path
import subprocess
import tempfile

from generate import CAPSETS, Geometry, Problem, ROOT, subgroups
from one_cap_frames import bisector, corners_for, dual_for, imat, inverse, origin_frame
from one_cap_residues import IDENTITY, dot, product, residues, transform, winding


def require(test, message):
    if not test:
        raise ValueError(message)


def endpoints(p, choices):
    end = [-1] * len(p.reps)
    for option in choices:
        for q, target in p.options[option]:
            require(end[q] == -1, "overlapping chart")
            end[q] = target
    for q, y in enumerate(end):
        require(0 <= y < len(end) and end[y] == q and p.tag[q] == p.tag[y], "invalid endpoint")
        require(end[p.s2[q]] == p.s2[y] and end[p.s3[q]] == p.s3[y], "invalid square")
        z = q
        for _ in range(p.p[q]):
            z = p.s1[end[z]]
        require(z == q, "polygon return failed")
    return end


def all_problems():
    for family, caps in enumerate(CAPSETS):
        geo = Geometry(caps)
        groups = subgroups(geo.group) if family < 4 else [geo.group]
        yield family, geo, [Problem(geo, h) for h in groups]


def exact_gauges(data):
    canonical, moves, gram = {}, {}, {}
    for _, geo, _ in data:
        for f, t in enumerate(geo.tags):
            v = tuple(geo.pts[i] for i in geo.flags[f])
            canonical.setdefault(t, v)
            require(gram.setdefault(t, geo.metric[f]) == geo.metric[f], "inconsistent Gram indexing")
    require(len(canonical) == 7, "unexpected number of metric flag types")
    corners = {t: corners_for(v) for t, v in canonical.items()}
    for _, geo, problems in data:
        rays = [tuple(geo.pts[i] for i in f) for f in geo.flags]
        gauge = [imat(origin_frame(canonical[t], v)) for t, v in zip(geo.tags, rays)]
        for f, t in enumerate(geo.tags):
            back = imat(inverse(gauge[f]))
            for r, n in enumerate((f, geo.s1[f], geo.s2[f], geo.s3[f])):
                u = geo.tags[n]
                forward = gauge[n] if r else product(imat(bisector(rays[f][0])), gauge[n])[0]
                step = product(back, forward)[0]
                key = t, r, u
                require(moves.setdefault(key, step) == step, "state-dependent shift outside metric gauge")
                face = [transform(step, v) for v in corners[u]]
                require(all(face[j] == corners[t][j] for j in range(4) if j != r), "mismatched face")
                require(dot(dual_for(corners[t])[0][r], face[r]) < 0, "folded flag")
        for p in problems:
            for option in p.options:
                for a, b in option:
                    require(geo.tags[p.reps[a]] == geo.tags[p.reps[b]], "endpoint changes the rigid frame type")
    for (t, r, u), m in moves.items():
        require(product(m, moves[u, r, t])[0] == IDENTITY, "noninverse relative frames")
        cols = list(zip(*m))
        lor = lambda x, y: x[3]*y[3] - 7*dot(x[:3], y[:3])
        factor = lor(cols[3], cols[3])
        require(factor > 0 and m[3][3] > 0 and all(lor(cols[i], cols[j]) ==
                (factor * (-7 if i < 3 else 1) if i == j else 0)
                for i in range(4) for j in range(4)), "invalid Lorentz frame")
    return corners, moves


def rooted(rows, start, tags, ranks):
    order = [start]
    index = {start: 0}
    code = []
    for i in order:
        neighbors = []
        for rank in ranks:
            j = rows[i].next[rank]
            if j not in index:
                index[j] = len(order)
                order.append(j)
            neighbors.append(index[j])
        code.append((tags[rows[i].state], *neighbors))
    require(len(order) == len(rows), "disconnected geometric template")
    return tuple(code)


def geometric_templates(data, records, corners, moves, visit=None):
    rooted_codes = [set() for _ in range(4)]
    unrooted = [set() for _ in range(4)]
    for family, _, problems in data:
        p = problems[0]
        cs = [corners[t] for t in p.tag]
        for choices in records[family, 0]:
            rank0 = endpoints(p, choices)
            ns = list(zip(rank0, p.s1, p.s2, p.s3))
            shifts = [[moves[p.tag[i], r, p.tag[n]] for r, n in enumerate(row)] for i, row in enumerate(ns)]
            for k in range(4):
                ranks = [r for r in range(4) if r != k]
                for comp in residues(cs, [ns], [shifts], 0, k):
                    code = rooted(comp.rows, 0, p.tag, ranks)
                    if code in rooted_codes[k]:
                        continue
                    winding(comp)
                    require(len({row.corners for row in comp.rows}) == len(comp.rows),
                            "distinct labels have the same ordered geometric corners")
                    family_codes = {rooted(comp.rows, i, p.tag, ranks) for i in range(len(comp.rows))}
                    rooted_codes[k].update(family_codes)
                    key = min(family_codes)
                    if visit is not None and key not in unrooted[k]:
                        visit(k, key, comp, cs)
                    unrooted[k].add(key)
    return rooted_codes, unrooted


def audit():
    raw = lzma.decompress((ROOT / "paper/witnesses.txt.xz").read_bytes())
    require(hashlib.sha256(raw).hexdigest() ==
            "2b045a757e33ba747338136fc6e757aeedee83e9b1544bf6ca5ac7ab47226592", "unexpected register")
    records = defaultdict(list)
    for row in raw.splitlines():
        c, j, *s = map(int, row.split())
        records[c, j].append(s)
    data = list(all_problems())
    corners, moves = exact_gauges(data)
    groups, unrooted = geometric_templates(data, records, corners, moves)
    print("Metric types, directed rank/type transitions:", len(corners), len(moves), flush=True)
    print("Unrooted residue templates by omitted rank:", [len(g) for g in unrooted], flush=True)
    print("Rooted residue templates by omitted rank:", [len(g) for g in groups], flush=True)
    with tempfile.TemporaryDirectory(prefix="endpoint-residue-") as work:
        path = Path(work)
        exe = path / "match"
        subprocess.run([os.environ.get("CXX", "c++"), "-O2", "-std=c++17",
                        str(Path(__file__).with_name("register_residue_match.cpp")), "-o", str(exe)], check=True)
        with (path / "input").open("w") as f:
            for k, codes in enumerate(groups):
                print(len(codes), file=f)
                for code in sorted(codes):
                    print(len(code), file=f)
                    for row in code:
                        print(*row, file=f)
            for family, geo, problems in data:
                for sub, p in enumerate(problems):
                    items = records[family, sub]
                    if not items:
                        continue
                    print(family, sub, len(p.reps), len(items), file=f)
                    for tab in (p.tag, p.s1, p.s2, p.s3):
                        print(*tab, file=f)
                    for choices in items:
                        print(*endpoints(p, choices), file=f)
        with (path / "input").open() as input_file:
            result = subprocess.run([str(exe)], stdin=input_file, text=True, check=True,
                                    stdout=subprocess.PIPE)
        print(result.stdout, end="")
    return (len(moves), [len(g) for g in unrooted], [len(g) for g in groups], result.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="recompute the exact template comparison")
    args = parser.parse_args()
    observed = audit()
    if args.check:
        expected = (32, [5, 5, 4, 3], [217, 23, 11, 7],
                    "Archive records 10242\nComponent maps 10242 243228 240772 131458\n"
                    "Verified directed rank edges 10323936 16553628 12536196 25489800\n")
        require(observed == expected, "template comparison totals changed")
