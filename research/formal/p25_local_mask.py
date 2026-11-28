"""Generate an exact p2_5 page using a short dictionary of all referenced masks."""
import argparse
from pathlib import Path
from bit_rup_absolute import bits
from bit_rup_shared import BASE, P, LEAN, TOTAL, mod, prefix, packfun
from p25_original_check import joined, compile_one
from p25_term_pages import read_pages

def replay(out, dirs, lean, p, rows):
    ns="Census.P25LocalMask."+prefix(p)
    glob="Census.P25SharedRup."+prefix(p)
    head=["namespace "+ns,"open Census.BitRup Census.BitRup.Lanes Census.P25SharedRup",
          "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false"]
    def put(suffix,imports,statements):
        m="P25Local"+prefix(p)+suffix
        f=out/(m+".lean")
        f.write_text("\n".join([*("import "+x for x in imports),*head,*statements,"end "+ns,""]))
        compile_one(out,m,lean,dirs,True)
        return m
    start=BASE+p*P
    earlier={}
    for row in rows:
        for ref in row["refs"]:
            if ref["id"]<start:
                earlier[ref["id"]]=bits(ref["lits"])
    ids=sorted(earlier)
    first=len(ids)
    index={v:i for i,v in enumerate(ids)}
    def local(r):
        return index[r] if r<start else first+r-start
    raw=[earlier[i] for i in ids]+[bits(x["lits"]) for x in rows]
    hints=[]
    for row in rows:
        target=bits(row["lits"])
        entry=0
        for k,r in enumerate(row["refs"][:-1]):
            diff=bits(r["lits"]) & ~target
            if not diff or diff&(diff-1):
                raise ValueError("non-unit antecedent")
            v=local(r["id"])*1024+diff.bit_length()-1
            entry|=v<<(32*k)
        hints.append(local(row["refs"][-1]["id"])+((len(row["refs"])-1+256*entry)<<20))
    dat=put("Data",["BitRupLocalMask",mod(p,"Data")],[*packfun("ids",ids),*packfun("raw",raw,8),
            *packfun("hints",hints,8),f"def old := oldCheck {glob}.code ids raw {start}",
            f"def newRows := newCheck {glob}.code raw {start} {first}", f"def deriv := rupCheck raw hints {first}"])
    imps=[];roots=[]
    for pred,n in [("old",first),("newRows",len(rows)),("deriv",len(rows))]:
        spans=[]
        for i in range(0,n,256):
            clauses=[]
            for j in range(i,min(i+256,n),16):
                k=min(16,n-j)
                label=f"ok_{pred}_{j}"
                clauses.append(f"theorem {label} : segment {pred} {j} {k} = true := by decide +kernel")
                spans.append((j,k,label))
            imps.append(put(pred+str(i),[dat],clauses))
        terms,root=joined(pred,spans,"all_"+pred)
        roots.append((terms,root))
    terms=[t for ls,_ in roots for t in ls]
    old,new,cert=[x for _,x in roots]
    put("Step",imps,[*terms,f"theorem bound (a : Nat → Bool) (h : ∀ i < {start}, Sparse.Satisfies a (table {glob}.code i)) :",
                     f"    ∀ i < {start+len(rows)}, Sparse.Satisfies a (table {glob}.code i) :=",
                     f"  extend a {glob}.code ids raw hints {start} {first} {len(rows)} h {old} {new} {cert}",
                     "#print axioms bound"])
    print("verified page",p,len(rows),"RUP rows using",first,"distinct earlier masks",flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("packet",type=Path);ap.add_argument("out",type=Path);ap.add_argument("page",type=int)
    ap.add_argument("--lean",type=Path,default=LEAN);ap.add_argument("--deps",type=Path,action="append",required=True)
    a=ap.parse_args()
    if not 0<=a.page<(TOTAL+P-1)//P:ap.error("invalid page")
    a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    for p,rows in read_pages(a.packet,a.page,a.page+1):
        replay(a.out,[a.out,*(d.resolve() for d in a.deps)],a.lean.resolve(),p,rows)
