"""Check model files directly and exhaust their complement with another SAT backend."""

import argparse
import struct
from pathlib import Path

from pysat.solvers import Solver

from audit_geometry import CAPSETS, Geometry, Problem, subgroups
from audit_sat import encode


def validate(p, end):
    n = len(end)
    assert sorted(end) == list(range(n))
    variables = set()
    for x, y in enumerate(end):
        assert end[y] == x and p.tag[y] == p.tag[x]
        assert end[p.s2[x]] == p.s2[y] and end[p.s3[x]] == p.s3[y]
        v = p.step[x][p.s1[y]]
        variables.add(v)
        z = x
        for _ in range(p.p[x]):
            z = p.s1[end[z]]
        assert z == x
    assert sum(len(p.options[i - 1]) for i in variables) == n
    assert all(end[x] == y for i in variables for x, y in p.options[i - 1])
    return sorted(variables)


def replay(p, path, backend):
    n = len(p.reps)
    seen = set()
    with Solver(name=backend) as s, path.open("rb") as f:
        encode(p, s)
        while record := f.read(2 * n):
            assert record not in seen
            seen.add(record)
            end = struct.unpack("<" + "H" * n, record)
            s.add_clause([-v for v in validate(p, end)])
        assert not s.solve(), "additional unlisted endpoint permutation"
    return len(seen)


def broken_hexagon(p):
    with Solver(name="minisat22") as weak, Solver(name="glucose4") as full:
        encode(p, weak, test_omit_hexagons=True)
        encode(p, full)
        while weak.solve():
            chosen = [v for v in weak.get_model() if 0 < v <= len(p.options)]
            end = dict(pair for v in chosen for pair in p.options[v - 1])
            for x, order in enumerate(p.p):
                trace = [x]
                for _ in range(order):
                    trace.append(p.s1[end[trace[-1]]])
                if trace[-1] != x:
                    assert order == 6 and not full.solve(assumptions=chosen)
                    print("Negative control, open hexagon:", trace, flush=True)
                    return
            weak.add_clause([-v for v in chosen])
    raise AssertionError("missing adversarial witness")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("case", type=int, choices=range(6))
    ap.add_argument("directory", type=Path)
    ap.add_argument("--solver", default="minisat22")
    ap.add_argument("--negative-control", action="store_true")
    args = ap.parse_args()
    geo = Geometry(CAPSETS[args.case])
    groups = [frozenset(geo.group)] if args.case >= 4 else subgroups(geo.group)
    for i, h in enumerate(groups):
        p = Problem(geo, h)
        if args.negative_control and i == 0:
            broken_hexagon(p)
        count = replay(
            p, args.directory / f"audit-models-{args.case}-{i}.bin", args.solver
        )
        print(args.solver, "valid, complement UNSAT:", args.case, i, count, flush=True)
