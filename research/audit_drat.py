"""Certify the absence of extra projected models with an external DRAT checker."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from pysat.formula import CNF
from pysat.solvers import Solver

from audit_geometry import CAPSETS, Geometry, Problem, subgroups
from audit_replay import validate
from audit_sat import encode


class Formula(CNF):
    def add_clause(self, clause):
        self.append(list(clause))


def blocked_formula(problem, records):
    cnf = Formula()
    encode(problem, cnf)
    for end in records:
        cnf.append([-v for v in validate(problem, end)])
    return cnf


def binary_records(path, n):
    with path.open("rb") as f:
        while data := f.read(2 * n):
            yield struct.unpack("<" + "H" * n, data)


def check_proof(checker, formula, proof):
    result = subprocess.run(
        [str(checker), str(formula), str(proof), "-t", "1000000"],
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    output = result.stdout.decode(errors="replace")
    if result.returncode or "s VERIFIED" not in output:
        raise RuntimeError(output[-4000:])


def certify(problem, records, checker, keep):
    cnf = blocked_formula(problem, binary_records(records, len(problem.reps)))
    formula = records.with_suffix(".cnf")
    proof = records.with_suffix(".drat")
    cnf.to_file(str(formula))
    with Solver(name="glucose4", bootstrap_with=cnf, with_proof=True) as solver:
        assert not solver.solve()
        steps = solver.get_proof()
    with proof.open("w") as f:
        for line in steps:
            print(line, file=f)
        # Some contradictory initial unit sets need no logged steps.
        if not steps or steps[-1].strip() != "0":
            print("0", file=f)
    check_proof(checker, formula, proof)
    print(
        records.stem,
        len(cnf.clauses),
        "clauses;",
        len(steps),
        "proof steps; VERIFIED",
        flush=True,
    )
    if not keep:
        formula.unlink()
        proof.unlink()


def check_fixture(path, checker):
    data = json.loads(path.read_text())
    geo = Geometry(CAPSETS[data["case"]])
    groups = subgroups(geo.group)
    problem = Problem(geo, groups[data["subgroup"]])
    records = list(map(tuple, data["endpoints"]))
    assert len(records) == len(set(records)) == 2
    with tempfile.TemporaryDirectory() as tmp:
        formula = Path(tmp) / "fixture.cnf"
        proof = Path(tmp) / "fixture.drat"
        blocked_formula(problem, records).to_file(str(formula))
        assert hashlib.sha256(formula.read_bytes()).hexdigest() == data["dimacs_sha256"]
        proof.write_text("\n".join(data["drat"]) + "\n")
        check_proof(checker, formula, proof)
    print("Verified two recorded models and their committed DRAT complement.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("case", type=int, choices=range(6))
    ap.add_argument("directory", type=Path)
    ap.add_argument("checker", type=Path)
    ap.add_argument("--subgroup", type=int)
    ap.add_argument(
        "--keep", action="store_true", help="retain DIMACS and DRAT next to model files"
    )
    ap.add_argument(
        "--fixture",
        type=Path,
        help="check the committed one-cap example without running a solver",
    )
    args = ap.parse_args()
    if args.fixture:
        if args.case != 0:
            ap.error("the fixture is for case 0")
        check_fixture(args.fixture, args.checker.resolve())
        raise SystemExit
    geo = Geometry(CAPSETS[args.case])
    groups = [frozenset(geo.group)] if args.case >= 4 else subgroups(geo.group)
    for i, h in enumerate(groups):
        if args.subgroup is None or i == args.subgroup:
            certify(
                Problem(geo, h),
                args.directory / f"audit-models-{args.case}-{i}.bin",
                args.checker.resolve(),
                args.keep,
            )
