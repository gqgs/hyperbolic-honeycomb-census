"""Generate one exact adaptive completion count for the declared three-cap prefix.

Reads only Tables.lean. No computed endpoint census is an input to the proof.
Run from this directory with python -B TrivialMaskPrefix.py --check.
"""
import argparse
from collections import Counter
from pathlib import Path

from three_cap_positive import lane, table_data

HERE = Path(__file__).resolve().parent
PREFIX = [1, 22, 43, 71, 89, 105, 119, 134, 157, 223, 233, 252, 259, 266, 269, 273]


def bits(values):
    return sum(1 << i for i in values)


def tree():
    n, first, _, _, _, orders, rows, options = table_data("p2_5")
    sizes = [lane(orders, x) for x in range(n)]
    supports = [[(x, lane(first, lane(v, x))) for x in range(n) if d >> x & 1]
                for d, v in options]
    inverse = {}
    for i, pairs in enumerate(supports):
        for x, y in pairs:
            assert (x, y) not in inverse
            inverse[x, y] = i
    rowbits = [bits(r) for r in rows]
    def visit(selected):
        mask = bits(selected)
        owners, to = [-1]*n, [-1]*n
        for i in selected:
            for x, y in supports[i]:
                if owners[x] != -1:
                    return ("clash", i, owners[x], x)
                owners[x], to[x] = i, y
        pending = None
        for x in range(n):
            y, route = x, []
            for _ in range(sizes[x]-1):
                i = owners[y]
                if i < 0:
                    break
                route.append(i)
                y = to[y]
            else:
                forced = inverse.get((y, x))
                why = (x, tuple(route), y)
                if forced is None:
                    return ("miss", why)
                if not (mask >> forced & 1):
                    if owners[y] != -1:
                        return ("force", why, forced, ("clash",forced,owners[y],y))
                    if pending is None:
                        pending = forced, why
        if pending is not None:
            forced, why = pending
            return ("force", why, forced, visit([forced, *selected]))
        candidates = []
        for j,r in enumerate(rows):
            if not mask & rowbits[j]:
                possible = sum(all(owners[x] < 0 for x,_ in supports[i]) for i in r)
                candidates.append((possible,len(r),j))
        if not candidates:
            assert all(i >= 0 for i in owners)
            return ("accept", tuple(selected))
        _,_,j = min(candidates)
        return ("split", j, tuple(visit([i, *selected]) for i in rows[j]))
    return visit(PREFIX)


def analyze(t):
    count = Counter()
    def walk(v,depth):
        count[v[0]] += 1
        count["depth"] = max(depth,count["depth"])
        if v[0] == "split":
            for child in v[2]:
                walk(child,depth+1)
        elif v[0] == "force":
            walk(v[3],depth+1)
    walk(t,1)
    return count


def literal(values):
    return "[" + ",".join(map(str, values)) + "]"


def hint(w):
    x, route, y = w
    return f".chain ⟨{x},{literal(route)},{y}⟩"


def flatten(root):
    ops = [None]
    hints = []
    def new(h):
        k = len(hints)
        hints.append(h)
        return k
    def walk(t, pos):
        tag = t[0]
        if tag == "clash":
            _, i, j, x = t
            ops[pos] = f".reject {new(f'.clash {i} {j} {x}')}"
        elif tag == "miss":
            ops[pos] = f".reject {new(hint(t[1]))}"
        elif tag == "accept":
            ops[pos] = f".accept {literal(t[1])}"
        elif tag == "force":
            _, w, i, child = t
            nxt = len(ops)
            ops[pos] = f".force {1<<i} {new(hint(w))} {nxt}"
            ops.append(None)
            walk(child, nxt)
        else:
            _, row, children = t
            first = len(ops)
            ops[pos] = f".split {row} {first}"
            ops.extend([None]*len(children))
            for j,c in enumerate(children):
                walk(c,first+j)
    walk(root,0)
    return ops,hints


def generated():
    _,_,_,_,_,_,rows,_ = table_data("p2_5")
    root = tree()
    units = []
    prefix = "TrivialMaskPrefix"
    pub = "Census.TrivialMask.Prefix"
    tree_stats = analyze(root)
    def make(t,m):
        stats = analyze(t)
        count = stats["accept"]
        total = sum(v for k,v in stats.items() if k!="depth")
        childproofs = []
        if t[0] == "clash":
            _,i,j,x=t
            body = f"zero_of _ _ (rejected_sound _ (.clash {i} {j} {x}) (by decide +kernel))"
            defs = []
        elif total<=45 and count<=1:
            ops,hints=flatten(t)
            k=len(units)
            defs=[f"private def hints{k} : Array Hint := #["+",".join(hints)+"]",
                  f"private def ops{k} : Array Op := #["+",".join(ops)+"]"]
            body=(f"run_sound p2_5 good_p2_5 (rules hints{k}) ops{k} {stats['depth']} 0 {m} {count} "
                  "(by decide +kernel)")
        elif t[0]=="force":
            _,w,i,child=t
            childproof=make(child,m|(1<<i))
            childproofs=[childproof]
            defs=[]
            body=(f"(force_count _ {m} {1<<i} (implied_sound _ _ ({hint(w)}) "
                  f"(by decide +kernel))).trans proof{childproof}")
        else:
            assert t[0]=="split"
            _,j,children=t
            row=rows[j]
            childproofs=[make(c,m|(1<<i)) for i,c in zip(row,children,strict=True)]
            defs=[]
            summation=f"(rfl : rowSum {m} [] = 0)"
            rest=0
            for tpos in reversed(range(len(row))):
                i,child=row[tpos],childproofs[tpos]
                child_count=units[child][1]
                summation=(f"(joinChoice {m} {i} {literal(row[tpos+1:])} {child_count} {rest} "
                           f"proof{child} {summation})")
                rest+=child_count
            body=f"joinRow {m} {literal(row)} {count} (by decide +kernel) {summation}"
        k=len(units)
        units.append((total,count,childproofs,[*defs,f"theorem proof{k} : count p2_5 {m} = {count} :=\n  {body}",""]))
        return k
    m = bits(PREFIX)
    root_proof = make(root,m)
    files={}
    names=[]
    group=[]
    cost=0
    owner=[]
    def save():
        no=len(names)
        nm=f"{prefix}Batch{no:02}"
        deps=sorted({owner[i] for k in group for i in units[k][2] if owner[i]!=no})
        head=["import TrivialMaskPrefixRules",*(f"import {names[i]}" for i in deps),"",
              "-- Generated by TrivialMaskPrefix.py. Every hint is kernel checked.",
              "set_option Elab.async false","set_option maxHeartbeats 0","set_option maxRecDepth 100000",
              "namespace "+pub,""]
        files[nm+".lean"]="\n".join([*head,*(line for k in group for line in units[k][3]),"end "+pub,""])
        names.append(nm)
    for k,(total,n,children,_) in enumerate(units):
        weight=2 if children else total+6*n
        if group and cost+weight>72:
            save()
            group=[]
            cost=0
        group.append(k)
        owner.append(len(names))
        cost+=weight
    if group: save()
    # Record the actual path order of the first eighteen rows.
    selected=[]
    for r in rows[:18]:
        choice=[i for i in r if m>>i&1]
        assert len(choice)==1
        if choice[0] not in selected: selected.insert(0,choice[0])
    assert bits(selected)==m
    files[prefix+".lean"]="\n".join([
        f"import {names[-1]}","",f"namespace {pub}","",
        f"def required : Nat := {m}",
        f"theorem required_options : required = mask {literal(PREFIX)} := by decide +kernel",
        f"theorem original_trace : trace required (p2_5.rows.take 18) [] = some {literal(selected)} := by decide +kernel",
        "theorem single_hit : (p2_5.rows.take 18).all (fun r => r.countP required.testBit == 1) = true := by decide +kernel",
        "/-- Exactly the original raw markings containing all sixteen specified chart options. -/",
        f"theorem completions : count p2_5 required = {tree_stats['accept']} := proof{root_proof}",
        "#print axioms completions","end "+pub,""])
    return files,tree_stats


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    args=ap.parse_args()
    files,stats=generated()
    for name,content in files.items():
        path=HERE/name
        if args.check:
            if path.read_text()!=content: raise SystemExit(f"stale: {name}")
        else: path.write_text(content)
    print(f"{len(files)} modules, {sum(len(s.encode()) for s in files.values())} bytes, {dict(stats)}")


if __name__ == "__main__":
    main()
