"""Generate an equivalent prefix replay using certified row-conflict masks."""
import argparse
from collections import Counter
from functools import reduce
from operator import or_
from pathlib import Path

from TrivialMaskPrefix import PREFIX, bits, literal, table_data, tree

HERE = Path(__file__).resolve().parent
MODULE = "TrivialMaskCompact"


def rows_book(rows, options):
    rows_of = [[j for j, r in enumerate(rows) if i in r] for i in range(len(options))]
    entries = []
    for i, js in enumerate(rows_of):
        partners = reduce(or_, (bits(rows[j]) for j in js), 0) & ~(1 << i)
        entries.append(f"⟨{literal(js)},{partners}⟩")
    out = ["import TrivialMaskCompactRules", "", "namespace Census.TrivialMask.RowConflicts",
           "set_option Elab.async false", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
           "def data : Array Entry := #[" + ",\n".join(entries) + "]", ""]
    chunks = []
    for start in range(0, len(options), 8):
        n=min(8,len(options)-start)
        chunks.append((start,n))
        out.append(f"private theorem c{start} : verified p2_5 data {start} {n} = true := by decide +kernel")
    joined=f"c{chunks[-1][0]}"
    for start,n in reversed(chunks[:-1]):
        joined=f"(combine (a := {n}) (b := {len(options)-start-n}) c{start} {joined})"
    out.extend(("", "theorem certified : GoodBook p2_5 data :=",
                f"  book_sound p2_5 good_p2_5 data {joined}", "#print axioms certified",
                "end Census.TrivialMask.RowConflicts",""))
    return "\n".join(out)


def compress(t,rows):
    tag=t[0]
    if tag=="split":
        _,j,children=t
        keep=tuple((i,compress(c,rows)) for i,c in zip(rows[j],children,strict=True) if c[0]!="clash")
        return ("split",j,keep)
    if tag=="force":
        _,w,i,c=t
        if c[0]=="clash":
            return ("reject",w)
        return ("force",w,i,compress(c,rows))
    if tag=="miss":
        return ("reject",t[1])
    assert tag=="accept"
    return t


def census(t):
    counter=Counter({t[0]:1})
    if t[0]=="split":
        for _,c in t[2]: counter+=census(c)
    elif t[0]=="force":
        counter+=census(t[3])
    return counter


def witness(w):
    x,route,y=w
    return f"⟨{x},{literal(route)},{y}⟩"


def compact_tape(t,option_count):
    ops=[None]
    hs=[]
    def add(w):
        k=len(hs)
        hs.append(witness(w))
        return k
    def walk(v,pos):
        if v[0]=="accept":
            ops[pos]=f".accept {literal(v[1])}"
            return 1
        if v[0]=="reject":
            ops[pos]=f".reject {option_count+add(v[1])}"
            return 1
        if v[0]=="force":
            _,w,i,c=v
            nxt=len(ops)
            ops[pos]=f".force {1<<i} {add(w)} {nxt}"
            ops.append(None)
            return 1+walk(c,nxt)
        _,j,children=v
        nxt=len(ops)
        ops[pos]=f".splitPruned {j} 0 {nxt}"
        ops.extend([None]*len(children))
        return 1+max((walk(c,nxt+k) for k,(_,c) in enumerate(children)),default=0)
    depth=walk(t,0)
    return ops,hs,depth


def generate():
    *_,rows,options=table_data("p2_5")
    top=compress(tree(),rows)
    modules={MODULE+"Data.lean":rows_book(rows,options)}
    units=[]
    def make(t,m):
        stats=census(t)
        n=stats["accept"]
        children=[]
        defs=[]
        if sum(stats.values())<=14 and n<=1 and stats["split"]<=1:
            k=len(units)
            ops,hs,depth=compact_tape(t,len(options))
            defs=[f"private def h{k} : Array TrivialChain.Witness := #["+",".join(hs)+"]",
                  f"private def t{k} : Array Op := #["+",".join(ops)+"]"]
            proof=(f"run_sound p2_5 good_p2_5 (compactRules data certified h{k}) "
                   f"t{k} {depth} 0 {m} {n} (by decide +kernel)")
        elif t[0]=="force":
            _,w,i,c=t
            key=make(c,m|(1<<i))
            children.append(key)
            proof=(f"(force_count _ {m} {1<<i} (Prefix.implied_sound _ _ (.chain {witness(w)}) "
                   f"(by decide +kernel))).trans part{key}")
        else:
            _,j,edges=t
            allowed=[i for i,_ in edges]
            children=[make(c,m|(1<<i)) for i,c in edges]
            folded=f"(rfl : Prefix.rowSum {m} [] = 0)"
            rest=0
            for k in reversed(range(len(edges))):
                i,key=allowed[k],children[k]
                nn=units[key][0]
                folded=(f"(Prefix.joinChoice {m} {i} {literal(allowed[k+1:])} "
                        f"{nn} {rest} part{key} {folded})")
                rest+=nn
            proof=(f"joinAvailable data certified {m} {literal(rows[j])} {literal(allowed)} {n} "
                   f"(by decide +kernel) (by decide +kernel) {folded}")
        k=len(units)
        lines=[*defs,f"theorem part{k} : count p2_5 {m} = {n} :=\n  {proof}",""]
        cost=2 if children else sum(stats.values())+6*n
        units.append((n,children,lines,cost))
        return k
    final=make(top,bits(PREFIX))
    names=[]
    owner=[]
    group=[]
    cost=0
    def save():
        no=len(names)
        name=f"{MODULE}Batch{no:02}"
        deps=sorted({owner[i] for k in group for i in units[k][1] if owner[i]!=no})
        lines=["import "+MODULE+"Data",*(f"import {names[i]}" for i in deps),"",
               "set_option maxHeartbeats 0","set_option maxRecDepth 100000","set_option Elab.async false",
               "namespace Census.TrivialMask.RowConflicts","",*(line for k in group for line in units[k][2]),
               "end Census.TrivialMask.RowConflicts",""]
        modules[name+".lean"]="\n".join(lines)
        names.append(name)
    for k,(_,_,_,weight) in enumerate(units):
        if group and cost+weight>24:
            save()
            group=[]
            cost=0
        group.append(k)
        owner.append(len(names))
        cost+=weight
    if group: save()
    modules[MODULE+"Prefix.lean"]="\n".join([
        f"import {names[-1]}","","namespace Census.TrivialMask.RowConflicts",
        "/-- Replay using only preverified row conflicts and polygon-closing hints at this prefix. -/",
        f"theorem prefix_count : count p2_5 {bits(PREFIX)} = {units[final][0]} := part{final}",
        "#print axioms prefix_count","end Census.TrivialMask.RowConflicts",""])
    return modules,census(top)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    ap.add_argument("--data-only", action="store_true", help="emit only the row-conflict index used by upper-bound certificates")
    args=ap.parse_args()
    if args.data_only:
        *_, rows, options = table_data("p2_5")
        files,stats={MODULE+"Data.lean":rows_book(rows,options)},{}
    else:
        files,stats=generate()
    for name,src in files.items():
        path=HERE/name
        if args.check:
            if path.read_text()!=src: raise SystemExit(f"stale: {name}")
        else: path.write_text(src)
    print(f"{len(files)} modules, {sum(len(s.encode()) for s in files.values())} bytes, {dict(stats)}")

if __name__=="__main__":
    main()
