"""Regenerate Lean literals from the audit geometry and the archived option indices."""

import ast
import hashlib
import json
import lzma
import re
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from audit_geometry import CAPSETS, Geometry, Problem, cross, dot, subgroups


def literal(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def packed(xs):
    values = list(xs)
    assert all(0 <= x < 512 for x in values)
    return sum(x << (9 * i) for i, x in enumerate(values))


def verify_fixture():
    blocks = re.findall(
        r"^def block\d+ : CNF Nat := \((\[.*?\]) : List",
        (HERE / "Fixture.lean").read_text(),
        re.MULTILINE,
    )
    clauses = [a for block in blocks for a in ast.literal_eval(block)]
    signed = lambda t: (1 + t // 2) * (1 if t % 2 else -1)
    data = f"p cnf 611 {len(clauses)}\n" + "".join(
        " ".join(map(str, map(signed, c))) + " 0\n" for c in clauses
    )
    f = json.loads((ROOT / "census_audit_fixture.json").read_text())
    assert hashlib.sha256(data.encode()).hexdigest() == f["dimacs_sha256"]
    return [packed(row) for row in f["endpoints"]]


def main():
    witness = lzma.decompress((ROOT / "paper/witnesses.txt.xz").read_bytes())
    assert (
        hashlib.sha256(witness).hexdigest()
        == "2b045a757e33ba747338136fc6e757aeedee83e9b1544bf6ca5ac7ab47226592"
    )
    records = defaultdict(list)
    for line in witness.splitlines():
        c, j, *opts = map(int, line.split())
        assert opts == sorted(set(opts))
        records[c, j].append(sum(1 << i for i in opts))
    defs, problem_names = [], []
    for c, caps in enumerate(CAPSETS):
        g = Geometry(caps)
        groups = [frozenset(g.group)] if c >= 4 else subgroups(g.group)
        for j, h in enumerate(groups):
            p = Problem(g, h)

            def positive(f, g=g):
                a, b, d = (g.pts[t] for t in g.flags[f])
                return dot(a, cross(b, d)) > 0

            reverses = any(positive(g.action[k][0]) != positive(0) for k in h)
            options = []
            for opt in p.options:
                domain = sum(1 << x for x, y in opt)
                value = sum(y << (9 * x) for x, y in opt)
                options.append(f"⟨{domain},{value}⟩")
            rows = list(dict.fromkeys(tuple(i - 1 for i in row) for row in p.rows))
            signs = sum(1 << i for i, f in enumerate(p.reps) if positive(f))
            args = [
                len(p.reps),
                packed(p.s1),
                packed(p.s2),
                packed(p.s3),
                packed(p.tag),
                packed(p.p),
                signs,
                str(reverses).lower(),
                "#" + literal(options),
                literal(map(literal, rows)),
            ]
            name = f"p{c}_{j}"
            defs.append(
                "def " + name + " : Problem := ⟨" + ",".join(map(str, args)) + "⟩"
            )
            problem_names.append(name)
    assert len(problem_names) == 35
    (HERE / "Tables.lean").write_text(
        "import Finite\nnamespace Census\n" + "\n".join(defs) + "\nend Census\n"
    )
    with (HERE / "RuntimeData.lean").open("w") as f:
        f.write("import Tables\nnamespace Census\n")
        for c, g in sorted(records):
            vals = sorted(records[c, g])
            names = []
            for i in range(0, len(vals), 40):
                name = f"m{c}_{g}b{i // 40}"
                names.append(name)
                f.write(f"def {name} : List Nat := " + literal(vals[i : i + 40]) + "\n")

            def join(names):
                if len(names) == 1:
                    return names[0]
                mid = len(names) // 2
                return "(" + join(names[:mid]) + " ++ " + join(names[mid:]) + ")"

            f.write(f"def m{c}_{g} : List Nat := " + join(names) + "\n")
        f.write(
            "def archive : List (Nat × Problem × List Nat) := "
            + literal(f"({c},p{c}_{g},m{c}_{g})" for c, g in sorted(records))
            + "\nend Census\n"
        )
    endpoints = verify_fixture()
    return endpoints


if __name__ == "__main__":
    endpoints = main()
    print("Verified DIMACS fixture and generated 35 tables and the witness register.")
    print("Two packed fixture endpoints:", endpoints)
