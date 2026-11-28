"""Construct a blocked option-only CNF for one 336-flag table by separating open polygons.

Run trivial_search.py first. The solver supplies tentative chart selections.
Every additional base constraint comes from a path of length one less than
the prescribed face order. The output includes a local witness for every
clause. Candidate blockers are kept distinct from the geometric constraints.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from time import monotonic

from three_cap_positive import table_data, lane
from pysat.formula import CNF
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
NAMES = {"p0_5", "p1_4", "p2_5"}


def bits(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word -= low


def generate(name, directory, solver_name):
    if name not in NAMES:
        raise ValueError(name)
    n, s1, _, _, _, orders, rows, opts = table_data(name)
    sizes = [lane(orders, x) for x in range(n)]
    # Keep the order of audit_geometry.Problem.step for a byte-reproducible
    # SAT trace. Verify every chart and transition against the Lean literals.
    sys.path.insert(0, str(HERE.parent))
    from audit_geometry import CAPSETS, Geometry, Problem, subgroups
    c, j = map(int, name[1:].split("_"))
    g = Geometry(CAPSETS[c])
    audit = Problem(g, subgroups(g.group)[j])
    paths = audit.step
    for x in range(n):
        actual = {lane(s1,lane(v,x)): i+1 for i,(d,v) in enumerate(opts) if (d>>x)&1}
        if paths[x] != actual or len(actual) != sum((d>>x)&1 for d,_ in opts):
            raise ValueError(f"Ambiguous or unmatched transition at flag {x}")
    graph = [{i:y for y,i in row.items()} for row in paths]
    dom = [0] + [d for d,_ in opts]
    directory.mkdir(parents=True, exist_ok=True)
    base = directory / name
    candidates = [int(s) for s in base.with_suffix(".masks").read_text().splitlines()]
    if candidates != sorted(set(candidates)):
        raise ValueError("Candidate masks must be in strict increasing order")
    formula = CNF()
    facts = []
    def add(row, fact):
        formula.append(list(row))
        facts.append(fact)
    for k, row in enumerate(rows):
        add([1+i for i in row], ["row", k])
    for i in range(1,len(dom)):
        for j in range(1,i):
            overlap = dom[i] & dom[j]
            if overlap:
                add([-i,-j], ["clash",(overlap & -overlap).bit_length()-1])
    short = {}
    for x, size in enumerate(sizes):
        def walk(z, depth, prefix, used):
            if depth == size-1:
                want = paths[z].get(x)
                if want not in prefix:
                    clause = tuple(sorted(-i for i in prefix))
                    if want is not None and not (used & dom[want]):
                        clause += (want,)
                    short.setdefault(clause,x)
                return
            for i in prefix:
                if i in graph[z]:
                    walk(graph[z][i],depth+1,prefix,used)
                    return
            if len(prefix)<2:
                for y,i in paths[z].items():
                    if not (used & dom[i]):
                        walk(y,depth+1,(*prefix,i),used | dom[i])
        walk(x,0,(),0)
    for clause,x in short.items():
        add(clause,["path",x])
    for k,mask in enumerate(candidates):
        add([-(1+i) for i in bits(mask)],["block",k])
    misses = 0
    with Solver(name=solver_name,bootstrap_with=formula) as solver:
        while solver.solve():
            chosen = {i for i in solver.get_model() if 0 < i < len(dom)}
            separated = {}
            for x, size in enumerate(sizes):
                z=x
                support=set()
                for _ in range(size-1):
                    i=next(i for i in graph[z] if i in chosen)
                    support.add(i)
                    z=graph[z][i]
                want=paths[z].get(x)
                if want not in chosen:
                    clause=tuple(sorted(-i for i in support))
                    if want is not None:
                        clause+=(want,)
                    separated[clause]=x
            if not separated:
                raise ValueError(f"Found an additional unblocked solution: {sorted(chosen)}")
            for clause,x in separated.items():
                solver.add_clause(list(clause))
                add(clause,["path",x])
            misses+=1
    formula.to_file(str(base.with_suffix(".compact.cnf")))
    with base.with_suffix(".compact.facts").open("w") as stream:
        for fact in facts:
            print(json.dumps(fact,separators=(",",":")),file=stream)
    print(name, "UNSAT;", len(candidates),"candidate blockers;",len(formula.clauses),
          "clauses;",misses,"separated models;",dict(Counter(f[0] for f in facts)),flush=True)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("name",choices=sorted(NAMES))
    ap.add_argument("--directory",type=Path,default=HERE/".trivial-search")
    ap.add_argument("--solver",default="cadical195")
    args=ap.parse_args()
    start=monotonic()
    generate(args.name,args.directory,args.solver)
    print(f"{monotonic()-start:.2f} s")
