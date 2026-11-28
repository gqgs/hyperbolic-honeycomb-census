"""Solve/replay the unblocked dead-option disjunction with a plain LRAT checker.

The compact geometric metadata and requested final disjunction are checked
independently by dead_options.source.  This external arithmetic check is
distinct from the separate Lean-certified subset. It does not prove in Lean
that all geometric rows, or this LRAT derivation, are valid.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import resource
import subprocess
import time

from bit_rup_slice import backward, header
from dead_options import dimacs, source
from three_cap_positive import lane, table_data


def verify_geometry(table, clauses):
    """Use the packed Lean literal table. No search output or mask file is read."""
    n, s1, _, _, _, order, rows, options = table_data(table)
    steps, chart = [], {}
    for i, (domain, values) in enumerate(options):
        action = {x: lane(s1, lane(values, x)) for x in range(n) if domain >> x & 1}
        steps.append(action)
        for x,z in action.items():
            assert (x,z) not in chart
            chart[x,z] = i
    for clause, tag, x in clauses:
        ns = [-lit-1 for lit in clause if lit < 0]
        assert all(1 <= abs(lit) <= len(options) for lit in clause)
        if tag == "row":
            assert all(i+1 in clause for i in rows[x])
        elif tag == "clash":
            assert len(ns) == 2 and ns[0] != ns[1] and all(x in steps[i] for i in ns)
        elif tag == "path":
            assert 0 <= x < n
            z = x
            for _ in range(lane(order, x)-1):
                z = next(steps[i][z] for i in ns if z in steps[i])
            forced = chart.get((z,x))
            assert (forced is None or forced+1 in clause or
                    any(i != forced and options[i][0] & options[forced][0] for i in ns))
        else:
            raise ValueError(("nongeometric clause",tag))


def check_trace(cnf, trace):
    db = {j: c for j, c in enumerate(dimacs(cnf), 1)}
    original = len(db)
    size, hints, target = 0, 0, None
    with trace.open() as src:
        for line in src:
            fields = line.split()
            if not fields:
                continue
            j = int(fields[0])
            if fields[1] == "d":
                for old in fields[2:-1]:
                    db.pop(int(old), None)
                continue
            data = list(map(int, fields[1:]))
            sep = data.index(0)
            clause, proof = tuple(data[:sep]), data[sep + 1:-1]
            if j <= original or j in db or data[-1] != 0 or not proof:
                raise ValueError(("bad RUP row", j))
            false = set(clause)
            for off, prior in enumerate(proof):
                if not 0 < prior < j:
                    raise ValueError(("non-RUP / non-prior", j, prior))
                live = [x for x in db[prior] if x not in false]
                if not live:
                    if off != len(proof) - 1:
                        raise ValueError(("unused hints after conflict", j, off))
                    break
                if len(live) != 1:
                    raise ValueError(("antecedent is not unit", j, prior))
                false.add(-live[0])
            else:
                raise ValueError(("missing final conflict", j))
            db[j] = clause
            size += 1
            hints += len(proof)
            if not clause:
                target = j
    if target is None:
        raise ValueError("no empty clause")
    return target, size, hints


def solve(folder, save, solver, table):
    pure, targets = source(folder, table)
    verify_geometry(table, pure)
    del pure
    cnf = folder / f"{table}.dead.cnf"
    trace = save / f"{table}.dead.lrat"
    start = time.monotonic()
    with (save / f"{table}.solver.log").open("w") as out:
        sol = subprocess.run([str(solver), "--lrat", "--no-binary", "-q",
                              str(cnf), str(trace)], stdout=out)
    if sol.returncode != 20:
        raise RuntimeError(f"{table}: solver exit {sol.returncode}")
    final, allrows, allhints = check_trace(cnf, trace)
    _, nrows = header(cnf)
    init, _, (rows, hints, longest) = backward(trace, final, nrows, True)
    assert nrows in init
    print(table, "excludedOptions", len(targets), "inputCore", len(init) - 1,
          "learnedCore", rows, "hintsCore", hints, "maxHints", longest,
          "fullReplay", allrows, allhints, "seconds", round(time.monotonic()-start, 1),
          "cnf", sha256(cnf.read_bytes()).hexdigest(),
          "lrat", sha256(trace.read_bytes()).hexdigest(), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to check every certificate assertion.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input", type=Path, default=Path(".trivial-search"))
    p.add_argument("--save", type=Path, default=Path(".dead-options"))
    p.add_argument("--solver", type=Path, default=Path("../lean-4.24.0-linux/bin/cadical"))
    p.add_argument("tables", nargs="*", default=["p2_5", "p1_4", "p0_5"])
    args = p.parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (940 << 20, 940 << 20))
    args.save.mkdir(exist_ok=True)
    for t in args.tables:
        solve(args.input, args.save, args.solver, t)
