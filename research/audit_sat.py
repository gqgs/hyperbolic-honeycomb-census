"""Independent all-model SAT audit. Requires python-sat (PySAT)."""

import argparse
import struct
from collections import defaultdict
from pathlib import Path

from pysat.solvers import Solver

from audit_geometry import CAPSETS, Geometry, Problem, subgroups


def encode(p, solver, *, test_omit_hexagons=False):
    next_var = len(p.options) + 1

    def fresh():
        nonlocal next_var
        t = next_var
        next_var += 1
        return t

    def amo(row):
        row = sorted(set(row))
        # Sequential prefix variables encode at-most-one without choosing a
        # distinguished satisfying extension of the auxiliary variables.
        prev = None
        for i, x in enumerate(row):
            if prev is not None:
                solver.add_clause([-prev, -x])
            if i + 1 < len(row):
                y = fresh()
                solver.add_clause([-x, y])
                if prev is not None:
                    solver.add_clause([-prev, y])
                prev = y

    for row in set(map(tuple, p.rows)):
        solver.add_clause(row)
        amo(row)
    domains = [set()] + [{a for a, b in o} for o in p.options]
    compatible = [set() for _ in domains]
    for i in range(1, len(domains)):
        compatible[i] = {
            j
            for j in range(1, len(domains))
            if i == j or domains[i].isdisjoint(domains[j])
        }
    # A triangle closes iff its first two transitions force the third.
    # For a 4- or 6-gon the halfway map must be an involution. Encode
    # real two- and three-step walks by implications, with a symmetric
    # halfway variable and an at-most-one condition on its destinations.
    second = defaultdict(dict)
    half = {}
    half_rows = defaultdict(set)

    def halfway(i, k):
        key = tuple(sorted((i, k)))
        if key not in half:
            half[key] = fresh()
        v = half[key]
        half_rows[i].add(v)
        half_rows[k].add(v)
        return v

    for x, row in enumerate(p.step):
        for y, a in row.items():
            for z, b in p.step[y].items():
                if b not in compatible[a]:
                    continue
                if p.p[x] == 3:
                    c = p.step[z].get(x)
                    if c in (a, b):
                        continue
                    solver.add_clause([-a, -b] if c is None else [-a, -b, c])
                elif p.p[x] == 4:
                    solver.add_clause([-a, -b, halfway(x, z)])
                elif not test_omit_hexagons:
                    if z not in second[x]:
                        second[x][z] = fresh()
                    solver.add_clause([-a, -b, second[x][z]])
    for x, ders in second.items():
        amo(ders.values())
        for y, v in ders.items():
            for z, a in p.step[y].items():
                solver.add_clause([-v, -a, halfway(x, z)])
    for row in half_rows.values():
        amo(row)
    return next_var - 1


def run(case, index, output, backend):
    geo = Geometry(CAPSETS[case])
    groups = [frozenset(geo.group)] if case >= 4 else subgroups(geo.group)
    p = Problem(geo, groups[index])
    with Solver(name=backend) as solver, output.open("wb") as out:
        last = encode(p, solver)
        n = len(p.reps)
        print(
            "begin",
            case,
            index,
            "flags",
            n,
            "vars",
            last,
            "clauses",
            solver.nof_clauses(),
            flush=True,
        )
        count = 0
        while solver.solve():
            chosen = [v for v in solver.get_model() if 0 < v <= len(p.options)]
            end = [-1] * n
            for v in chosen:
                for a, b in p.options[v - 1]:
                    assert end[a] == -1
                    end[a] = b
            assert min(end) >= 0
            for x, order in enumerate(p.p):
                y = x
                for j in range(order):
                    y = p.s1[end[y]]
                assert y == x
            out.write(struct.pack("<" + "H" * n, *end))
            solver.add_clause([-v for v in chosen])
            count += 1
        print("UNSAT after projected models", case, index, count, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("case", type=int, choices=range(6))
    ap.add_argument("subgroup", type=int)
    ap.add_argument("output", type=Path)
    ap.add_argument("--solver", default="cadical195")
    args = ap.parse_args()
    run(args.case, args.subgroup, args.output, args.solver)
