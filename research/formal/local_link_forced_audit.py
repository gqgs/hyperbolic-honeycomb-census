"""Independently audit full colored-edge-fan transports and the original dictionaries.

Read the Lean literals. Construct all rooted, tag- and color-preserving bijections
of complete two-rank fibers by simultaneous breadth-first search. This code does
not import the chart generator, its integer metric transports, or its proof hints.
"""
from argparse import ArgumentParser
from collections import deque
from pathlib import Path
import re


def ints(text, name):
    match = re.search(rf"^private def {name} : Array Nat := #\[([^\]]*)\]", text, re.M)
    return [int(x, 0) for x in match[1].split(",")]


def slots(w, n):
    return [(w >> (9 * i)) % 512 for i in range(n)]


def rooted_chart(moves, tags, start, target):
    forward = {start: target}
    reverse = {target: start}
    todo = deque([start])
    while todo:
        x = todo.popleft()
        y = forward[x]
        if tags[x] != tags[y]:
            return None
        for move in moves:
            u, v = move[x], move[y]
            if u in forward:
                if forward[u] != v:
                    return None
            else:
                if v in reverse:
                    return None
                forward[u] = v
                reverse[v] = u
                todo.append(u)
    return forward


def main():
    p = ArgumentParser(description=__doc__)
    base = Path(__file__).resolve().parent
    p.add_argument("--quotient", type=Path, default=base / ".local-quotient/LocalQuotientData.lean")
    p.add_argument("--fans", type=Path, default=base / ".physical-chart/GeometricPhysicalChartData.lean")
    a = p.parse_args()
    words = (base / "LocalLinkData.lean").read_text()
    tables = (base / "Tables.lean").read_text().splitlines()
    raw = a.quotient.read_text()
    fans = a.fans.read_text()
    for c in range(6):
        g = ints(words, f"words{c}")
        axis = slots(g[0], 336)
        moves = [slots(w, 336) for w in g[4:6]]
        tags = slots(g[6], 336)
        packed = ints(fans, f"packed{c}")
        roots = slots(packed[0], 30)
        assert roots == [axis.index(i) for i in range(30)]
        codes = slots(packed[1], 336)
        ids = slots(packed[2], 336)
        masks = ints(fans, f"geometricMasks{c}")
        charts = []
        for i, source in enumerate(roots):
            for target in range(336):
                mapping = rooted_chart(moves, tags, source, target)
                assert (mapping is not None) == bool((masks[ids[target]] >> i) & 1)
                if mapping is None:
                    continue
                assert set(mapping) == {r for r in range(336) if axis[r] == i}
                assert set(mapping.values()) == {r for r in range(336) if axis[r] == axis[target]}
                for x, y in mapping.items():
                    visit = target
                    for k in range(codes[x] // 2):
                        visit = moves[(codes[x] + k) % 2][visit]
                    assert y == visit
                charts.append(mapping)
        totals = [0, 0]
        if c < 4:
            for j in range((6, 5, 6, 16)[c]):
                code = int(re.search(rf"^def data{c}_{j} : Data := ⟨(0x[0-9a-f]+)", raw, re.M)[1], 16)
                lanes = slots(code, 336)
                row = next(s for s in tables if s.startswith(f"def p{c}_{j} : Problem"))
                options = [tuple(map(int, m)) for m in re.findall(r"⟨(\d+),(\d+)⟩", row.split("#[")[1].split("]")[0])]
                bank = {v: k for k,v in enumerate(options)}
                assert len(bank) == len(options)
                hit = set()
                lane_index = {}
                for k, (domain, value) in enumerate(options):
                    for x in range(domain.bit_length()):
                        if (domain >> x) & 1:
                            key = (x, (value >> (9*x)) % 512)
                            assert key not in lane_index
                            lane_index[key] = k
                for mapping in charts:
                    rel = {(lanes[x],lanes[y]) for x,y in mapping.items()}
                    rel |= {(y,x) for x,y in rel}
                    if len({x for x,_ in rel}) != len(rel):
                        totals[0] += 1
                        continue
                    key = (sum(1 << x for x,_ in rel),sum(y << (9*x) for x,y in rel))
                    k = bank[key]
                    assert all(lane_index[x,y] == k for x,y in rel)
                    hit.add(k)
                    totals[1] += 1
                assert len(hit) == len(options)
        print(f"case {c}: {len(charts)} complete charts; {totals[0]} collisions, {totals[1]} option incidences")


if __name__ == "__main__":
    main()
