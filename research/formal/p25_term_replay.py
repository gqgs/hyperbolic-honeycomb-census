"""Compile flat CRUP rows into ordinary Lean terms with a denial argument per literal."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
from collections import defaultdict
from p25_original import read_original
from trivial_search_check_upper import take, words

HERE=Path(__file__).resolve().parent
NS="Census.P25TermReplay"

def proposition(clause):
    return " → ".join([*(f"a {lit//2} = {str(lit%2==0).lower()}" for lit in clause), "False"])

def app(ref, reason):
    return " ".join([f"q{ref} H", *reason])

def prove(i, c, refs, bank):
    var={l:f"d{j}" for j,l in enumerate(c)}
    original=set(c)
    lines=[f"theorem q{i} {{a : Nat → Bool}} (H : Base a) : {proposition(c)} :=",
           "  fun "+" ".join(var.values())+" =>"]
    for j,r in enumerate(refs[:-1]):
        parent=bank[r]
        missing=set(parent)-original
        if len(missing)!=1:
            raise ValueError((i,r,"not simultaneous"))
        unit,=missing
        how="mustTrue" if unit%2 else "mustFalse"
        arguments=["u" if x==unit else var[x] for x in parent]
        lines.append(f"    let h{j} := {how} (fun u => {app(r,arguments)})")
        var[unit^1]=f"h{j}"
    lines.append("    "+app(refs[-1],[var[l] for l in bank[refs[-1]]]))
    return lines

def emit(tmp,n,per):
    base=[c for c,_,_ in read_original(tmp)]
    src=tmp/"p2_5.rup.xz"
    manifest={l.split()[1]:l.split()[0] for l in (HERE/"trivial_search_upper.sha256").read_text().splitlines()}
    if sha256(src.read_bytes()).hexdigest()!=manifest[src.name]:raise ValueError(src.name)
    rs=iter(words(lzma.decompress(src.read_bytes()),b"CRUP1"))
    bank=list(base)
    source=set()
    groups=[]
    for j in range(n):
        c=tuple(take(rs) for _ in range(take(rs)))
        refs=tuple(take(rs) for _ in range(take(rs)))
        if not c or not refs or any(r>=len(bank) for r in refs) or len(c)!=len(set(c)):
            raise ValueError(j)
        source.update(r for r in refs if r<len(base))
        if j%per==0:groups.append([])
        groups[-1].append(prove(len(bank),c,refs,bank))
        bank.append(c)
    return bank,source,groups

def write(out,name,imports,declarations):
    s="\n".join([*("import "+mod for mod in imports),"",f"namespace {NS}","open BitRup.Terms",
                 "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false",
                 *declarations,"end "+NS,""])
    p=out/(name+".lean")
    if not p.exists() or p.read_text()!=s:p.write_text(s)
    return name

def generate(packet,out,n,group):
    out.mkdir(parents=True,exist_ok=True)
    bank,base,groups=emit(packet,n,group)
    first=len(bank)-n
    core=write(out,"P25TermBasis",["P25UpperOriginalData","BitRupTerms"],
      ["def Base (a : Nat → Bool) := ∀ i < 54960, Curry a (P25UpperChunks.original i)"])
    srcs=[]
    ids=sorted(base)
    for k in range(0,len(ids),group):
        decl=[]
        for i in ids[k:k+group]:
            decl.extend([f"theorem q{i} {{a : Nat → Bool}} (H : Base a) : {proposition(bank[i])} :=",
                         f"  H {i} (by decide)"])
        srcs.append(write(out,f"P25TermInputs{k//group:05}",[core],decl))
    inputs=write(out,"P25TermInputs",srcs,[])
    modules=[core,*srcs,inputs]
    before=inputs
    for k,rows in enumerate(groups):
        name=f"P25TermPage{k:05}"
        modules.append(write(out,name,[before],[l for rr in rows for l in rr]))
        before=name
    # The final term is independently checked for original table selectors.
    i=first+n-1
    c=str(list(bank[i])).replace(" ","")
    material=["abbrev ok (ids : List Nat) := (TrivialMask.mask ids).testBit",
       f"theorem consequence (ids : List Nat) (H : ∀ j<54960, BitRup.Sparse.Satisfies (ok ids) (P25UpperChunks.original j)) :",
       f"    BitRup.Sparse.Satisfies (ok ids) {c} :=",
       f"  (curry_iff _ _).mp (q{i} (a:=ok ids) (fun j hj => (curry_iff _ _).mpr (H j hj)))",
       "#print axioms consequence"]
    modules.append(write(out,"P25TermResult",[before,"TrivialMask"],material))
    (out/"terms.modules").write_text("\n".join(modules)+"\n")
    print(len(ids),"source declarations,",n,"learned,",len(modules),"modules",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--count",type=int,default=1024)
    p.add_argument("--group",type=int,default=64)
    a=p.parse_args()
    generate(a.packet,a.out,a.count,a.group)
