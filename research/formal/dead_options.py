"""Generate blocker-free compact certificates against the actual Lean option tables.

Prerequisite: the compact CNF and its per-clause facts under .trivial-search.
The separate .dead.cnf final disjunction supplies only candidate IDs, never
premises.  DIMACS is one-based; the public Lean options are zero-based.
"""
import argparse
import json
from pathlib import Path


def dimacs(path):
    with path.open() as src:
        for line in src:
            if line[0] not in "cp":
                clause = tuple(map(int, line.split()))
                assert clause[-1] == 0
                yield clause[:-1]


def source(folder, table):
    compact = dimacs(folder / f"{table}.compact.cnf")
    dead = dimacs(folder / f"{table}.dead.cnf")
    with (folder / f"{table}.compact.facts").open() as facts:
        clauses = []
        for clause, fact in zip(compact, facts, strict=True):
            tag, data = json.loads(fact)
            if tag == "block":
                continue
            assert next(dead) == clause
            clauses.append((clause, tag, data))
    targets = next(dead)
    assert len(set(targets)) == len(targets) and min(targets) > 0
    assert next(dead, None) is None
    return clauses, targets


def direct(clauses, targets):
    rows, pairs = {}, {}
    for clause, tag, data in clauses:
        if tag == "row":
            rows[data] = clause
        if len(clause) == 2 and max(clause) < 0:
            assert clause[0] < clause[1] and tag in ("clash", "path")
            key = frozenset(-x for x in clause)
            hint = 0 if tag == "clash" else 1 + data
            if key not in pairs or hint == 0:
                pairs[key] = hint
    result = []
    for v in targets:
        witnesses = []
        for r, options in rows.items():
            if all(frozenset((v, k)) in pairs for k in options):
                entries = [(k - 1, pairs[frozenset((v, k))]) for k in options]
                witnesses.append((sum(h != 0 for _, h in entries), r, entries))
        if witnesses:
            _, r, entries = min(witnesses)
            result.append((v - 1, r, entries))
    return result


def lean_data(table, entries):
    name = table.replace("_", "").upper()
    lines = ["import DeadOptions", f"import trivial_search_{table}", "",
             f"namespace Census.DeadOptions.{name}", f"open TrivialMask TrivialChain.{table}",
             "set_option Elab.async false", "set_option maxRecDepth 20000",
             "set_option maxHeartbeats 0", ""]
    for v, r, facts in entries:
        pretty = ",".join(f"({k},{h})" for k, h in facts)
        lines.extend([f"private def f{v} : List (Nat × Nat) := [{pretty}]",
                      f"private theorem check{v} : rowOK problem index {v} {r} f{v} = true := by decide +kernel",
                      f"theorem excludes{v} {{ids : List Nat}} (sol : ids∈fullSolutions problem) : {v} ∉ ids :=",
                      f"  row_excludes cleanOptions good_{table} index indexed {v} {r} f{v} check{v} sol", ""])
    options = ",".join(str(v) for v, _, _ in entries)
    lines.extend([f"def options : List Nat := [{options}]", "",
                  "theorem excluded {ids : List Nat} (sol : ids∈fullSolutions problem) :",
                  "    ∀ i ∈ options, i ∉ ids := by", "  unfold options"])
    for v, _, _ in entries:
        lines.append(f"  apply excludes_cons (excludes{v} sol)")
    lines.extend(["  simp", "", "#print axioms excluded", f"end Census.DeadOptions.{name}"])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=Path(".trivial-search"))
    parser.add_argument("tables", nargs="*", default=["p2_5", "p1_4", "p0_5"])
    args = parser.parse_args()
    for t in args.tables:
        c, targets = source(args.dir, t)
        direct_rows = direct(c, targets)
        path = Path("DeadOptions" + t.replace("_", "").upper() + ".lean")
        path.write_text(lean_data(t, direct_rows))
        print(t, len(direct_rows), "of", len(targets), flush=True)
