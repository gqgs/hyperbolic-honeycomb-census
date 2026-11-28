"""Generate a compact p2_5 branch while retaining original one-based source indices."""
from pathlib import Path
import argparse
import json


def condition(base, output, units, facts=None, mapping=None):
    if output.resolve() == base.resolve():
        raise ValueError("choose an output distinct from the input")
    source = base.read_text().splitlines()
    header, = [l for l in source if l.startswith("p cnf ")]
    _, _, nvars, nclauses = header.split()
    if not units or any(not (1 <= abs(v) <= int(nvars)) for v in units):
        raise ValueError("invalid DIMACS unit")
    rows = [l for l in source if l and not l.startswith(("c","p"))]
    if len(rows) != int(nclauses) or any(l.split()[-1] != "0" for l in rows):
        raise ValueError("requires one complete DIMACS clause per line")
    source_ids = list(range(1, len(rows) + 1))
    if facts:
        if any(v < 1 for v in units):
            raise ValueError("candidate restriction requires positive option assumptions")
        rules = list(map(json.loads, facts.read_text().splitlines()))
        if len(rules) != len(rows):
            raise ValueError("unaligned facts and input")
        # Deleting incompatible candidate blockers weakens the formula. The
        # eventual certificate depends only on included concrete clauses.
        source_ids = [i for i, (r, c) in enumerate(zip(rules, rows), 1)
                      if r[0] != "block" or set(-v for v in units).issubset(map(int, c.split()[:-1]))]
    kept = [rows[i - 1] for i in source_ids]
    output.write_text(f"p cnf {nvars} {len(kept)+len(units)}\n" +
                      "\n".join(kept + [f"{v} 0" for v in units]) + "\n")
    if mapping:
        # Positive entries index the original input; negative entries are
        # minus one-based indices into the user-specified unit assumptions.
        mapping.write_text("".join(f"{v}\n" for v in
                           source_ids + [-i for i in range(1,len(units)+1)]))
    return source_ids

if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cnf",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("units",type=int,nargs="+")
    ap.add_argument("--facts",type=Path,help="retain only blockers whose candidate contains each positive unit")
    ap.add_argument("--mapping",type=Path)
    args=ap.parse_args()
    condition(args.cnf,args.output,args.units,args.facts,args.mapping)
