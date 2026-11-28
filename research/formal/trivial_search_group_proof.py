"""Build a proof that a polygon-forced row-cover prefix permits exactly its listed masks.

By default reproduce the first two-result group of the compressed p2_5 cover experiment.
The actual flag table is the only search input. The output assertion is set membership.
"""
from argparse import ArgumentParser
from pathlib import Path
from collections import Counter

from three_cap_positive import HERE, lane, table_data

DEFAULT = [15, 105, 173, 221]


def proof(seed=DEFAULT, name="Group0"):
    n, s1, _, _, _, periods, rows, charts = table_data("p2_5")
    successors = []
    index = {}
    for i,(domain, value) in enumerate(charts):
        step = {x:lane(s1, lane(value,x)) for x in range(n) if domain >> x & 1}
        for x,y in step.items():
            if (x,y) in index:
                raise ValueError("nonunique closing chart")
            index[x,y] = i
        successors.append(step)
    order = [lane(periods,x) for x in range(n)]
    rowbits = [sum(1<<i for i in r) for r in rows]
    domains = [c[0] for c in charts]
    found = set()
    nodes = {}

    def visit(m):
        if m in nodes:
            return
        owners = {}
        p = m
        while p:
            b = p & -p
            i = b.bit_length()-1
            for x,z in successors[i].items():
                if x in owners:
                    nodes[m] = ("clash",i)
                    return
                owners[x] = i,z
            p ^= b
        pending = None
        for x in range(n):
            route, z = [], x
            for _ in range(order[x]-1):
                if z not in owners:
                    break
                i,z = owners[z]
                route.append(i)
            else:
                j = index.get((z,x))
                w = f"⟨{x},[{','.join(map(str,route))}],{z}⟩"
                if j is None:
                    nodes[m] = ("miss",w)
                    return
                if not (m >> j & 1):
                    if any(y in owners for y in successors[j]):
                        nodes[m] = ("overlap",w,j)
                        return
                    if pending is None:
                        pending = (w,j)
        if pending:
            w,j = pending
            visit(m | 1<<j)
            nodes[m] = ("force",w,j)
            return
        missing = [(k,r) for k,r in enumerate(rows) if not (rowbits[k] & m)]
        if not missing:
            found.add(m)
            nodes[m] = ("done",)
            return
        blocked = sum(1<<x for x in owners)
        k,r = min(missing,key=lambda kr: (sum(not (domains[i] & blocked) for i in kr[1]),kr[0]))
        viable = [i for i in r if not (domains[i] & blocked)]
        for i in viable:
            visit(m | 1<<i)
        nodes[m] = ("split",k,viable)

    seed_mask = sum(1 << i for i in set(seed))
    visit(seed_mask)
    seen = {}
    ns = "Census.TrivialCompact." + name
    lines = ["import trivial_search_group_cover", "namespace " + ns,
             "open TrivialMask TrivialMask.RowConflicts GroupCover",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
             "set_option Elab.async false", "set_option exponentiation.threshold 1024", f"def candidates : List Nat := {sorted(found)}"]
    for mask,node in nodes.items():
        kind,*args = node
        name_here = "node" + str(len(seen))
        seen[mask] = name_here
        lines += [f"private theorem {name_here} : Covers {mask} candidates :="]
        if kind == "clash":
            lines += [f"  dead (clash_impossible certified (i := {args[0]}) (by decide +kernel))"]
        elif kind == "miss":
            lines += [f"  dead (missing {args[0]} (by decide +kernel) (by decide +kernel))"]
        elif kind == "overlap":
            w,i = args
            lines += [f"  GroupCover.step (m := {mask}) (extra := 2^{i}) (need (i := {i}) {w} (by decide +kernel) (by decide +kernel))",
                      f"    (dead (clash_impossible certified (i := {i}) (by decide +kernel)))"]
        elif kind == "force":
            w,i = args
            lines += [f"  GroupCover.step (m := {mask}) (extra := 2^{i}) (need (i := {i}) {w} (by decide +kernel) (by decide +kernel))",
                      f"    {seen[mask | 1<<i]}"]
        elif kind == "done":
            lines += ["  finish (by decide +kernel) (by decide +kernel)"]
        else:
            k, viable = args
            lines += [f"  GroupCover.casesOn (m := {mask}) {k} {rows[k]} {viable} (by decide +kernel) (by decide +kernel)"]
            chain = "empty"
            for i in reversed(viable):
                chain = f"(more {seen[mask | 1<<i]} {chain})"
            lines += ["    " + chain]
    lines += [f"theorem covers : Covers {seed_mask} candidates := {seen[seed_mask]}",
              "#print axioms covers", "end " + ns, ""]
    stats = Counter(node[0] for node in nodes.values())
    return "\n".join(lines), sorted(found), stats


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int, nargs="+", default=DEFAULT)
    p.add_argument("--namespace", default="Group0")
    p.add_argument("--output", type=Path, default=HERE/"trivial_search_group0.lean")
    p.add_argument("--check", action="store_true")
    a=p.parse_args()
    src,models,stats=proof(a.seed,a.namespace)
    if a.check:
        if a.output.read_text()!=src:
            raise ValueError("stale conditional cover")
    else:
        a.output.write_text(src)
    print(len(models),"candidate masks;",sum(stats.values()),"states;",dict(stats))
