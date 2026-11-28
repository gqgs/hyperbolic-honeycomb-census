"""Certify a 1-by-2-by-6 residual upper bound; read Tables.lean directly.

The three designated edge rows are the only split coordinates. The score at a
complete chart cover is one; the polygon and rank validity predicate is never
tested there. All chart closures, impossibilities and arithmetic sums are replayed
by Lean on the original selector.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from three_cap_positive import HERE, lane, table_data

SEED = [1,54,105,119,190,233,252,259,267,269,308,333,359,365]
AXES = [3,4,10]


def generate():
    n, rank1, _, _, _, orders, rows, charts = table_data("p2_5")
    order = [lane(orders,x) for x in range(n)]
    steps = []
    lookup = {}
    for i,(domain, value) in enumerate(charts):
        step = {x:lane(rank1, lane(value,x)) for x in range(n) if domain>>x&1}
        for x,z in step.items():
            if (x,z) in lookup:
                raise ValueError("ambiguous chart")
            lookup[x,z]=i
        steps.append(step)
    seed = sum(1 << i for i in SEED)
    declarations = []
    memo = {}
    terminals = set()
    choices = [set() for _ in AXES]
    stats = Counter()

    def prove(m, depth):
        key = depth,m
        if key in memo:
            return memo[key]
        context = {}
        fail = None
        for i in range(len(steps)):
            if m>>i&1:
                if any(x in context for x in steps[i]):
                    fail = ("clash",i)
                    break
                for x,z in steps[i].items():
                    context[x]=i,z
        pending = None
        if fail is None:
            for x in range(n):
                z, path = x, []
                for _ in range(order[x]-1):
                    if z not in context:
                        break
                    i,z = context[z]
                    path.append(i)
                else:
                    i = lookup.get((z,x))
                    w = f"⟨{x},[{','.join(map(str,path))}],{z}⟩"
                    if i is None:
                        fail = ("missing",w)
                        break
                    if not (m>>i&1):
                        if any(y in context for y in steps[i]):
                            fail = ("overlap",i,w)
                            break
                        if pending is None:
                            pending=i,w
        if fail is not None:
            kind,*args = fail
            stats[kind]+=1
            upper = 0
            if kind == "clash":
                i, = args
                body=f"deadUpper (clash_impossible certified (i := {i}) (by decide +kernel))"
            elif kind == "missing":
                w, = args
                body=f"deadUpper (missing {w} (by decide +kernel) (by decide +kernel))"
            else:
                i,w = args
                body=(f"extendUpper (extra := 2^{i}) (need (i := {i}) {w} (by decide +kernel) (by decide +kernel))\n"
                      f"    (deadUpper (clash_impossible certified (i := {i}) (by decide +kernel)))")
        elif pending:
            i,w = pending
            nxt,upper = prove(m | 1<<i,depth)
            body=(f"extendUpper (extra := 2^{i}) (need (i := {i}) {w} (by decide +kernel) (by decide +kernel)) {nxt}")
            stats["forced"]+=1
        elif depth == len(AXES):
            if any(sum(m>>i&1 for i in r)!=1 for r in rows):
                raise ValueError("coordinates failed to determine the remaining rows")
            terminals.add(m)
            upper = 1
            body = "fullUpper good_p2_5 _ (by decide +kernel)"
            stats["terminal"]+=1
        else:
            axis=AXES[depth]
            r=rows[axis]
            others = [(i,*prove(m | 1<<i, depth+1)) for i in r]
            upper = sum(h for _,_,h in others)
            choices[depth].update(i for i,_,h in others if h)
            chain = "endUpper"
            tail, right = [], 0
            for i,leaf,h in reversed(others):
                decl = "sum" + str(len(declarations))
                term = f"addUpper (i := {i}) (a := {h}) (b := {right}) {leaf} {chain}"
                tail = [i,*tail]
                right += h
                declarations.append(f"theorem {decl} : upperSum Census.p2_5 {m} {tail} ≤ {right} := {term}")
                chain = decl
            body=(f"splitUpper good_p2_5 (j := {axis}) (r := {r}) (by decide +kernel) {chain}")
            stats["axis"]+=1
        name = "upper" + str(len(declarations))
        declarations.append(f"theorem {name} : count Census.p2_5 {m} ≤ {upper} :=\n  {body}")
        memo[key] = name,upper
        return name,upper

    root, size=prove(seed,0)
    card=[len(s) for s in choices]
    if card != [1,2,6] or size!=12 or len(terminals)!=12:
        raise ValueError(f"unexpected terminal capacity: {card} {size} {len(terminals)}")
    title = "trivial_search_rectangle12"
    ns = "Census.TrivialRectangle.P25Sample"
    names=[]
    output={}
    prev="trivial_search_upper_rules"
    for i in range(0,len(declarations),10):
        name=title+f"_part{i//10:02d}"
        lines=["import "+prev,"namespace "+ns,
               "open TrivialMask TrivialMask.RowConflicts TrivialCompact.GroupCover",
               "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
               "set_option exponentiation.threshold 1024","set_option Elab.async false",
               *declarations[i:i+10],"end "+ns,""]
        output[name+".lean"]="\n".join(lines)
        prev=name
        names.append(name)
    output[title+".lean"]=(
        "import "+prev+"\nnamespace "+ns+"\nopen TrivialMask\n"
        f"def seed : Nat := {seed}\ntheorem upper : count Census.p2_5 seed ≤ 12 := {root}\n"
        "#print axioms upper\nend "+ns+"\n")
    return output, stats, [sorted(s) for s in choices]


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, default=HERE)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    out,stats,choices=generate()
    for filename,s in out.items():
        path=args.output/filename
        if args.check:
            if s!=path.read_text():
                raise ValueError("stale "+filename)
        else:
            path.write_text(s)
    print(len(out),"modules:",dict(stats),"allowed row choices:",choices)
