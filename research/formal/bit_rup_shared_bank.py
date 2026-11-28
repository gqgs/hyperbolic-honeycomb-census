"""Bind each incremental p2_5 clause page to one immutable final signed dictionary."""
import argparse
from pathlib import Path
import re
import lzma
import struct
from hashlib import sha256

from bit_rup_absolute import BASE, P
from bit_rup_shared import HERE, LEAN, TOTAL, prefix, mod, build_checked, forest
from bit_rup_slice import sha
from trivial_search_trim_upper import Reader

def emit(out, count):
    last=(count-1)//P
    root="P25SharedBank"
    base_ns="Census.P25SharedRup.Bank"
    def write(name, imports, lines):
        f=out/(name+".lean")
        body="\n".join([*("import "+m for m in imports),"","namespace "+base_ns,*lines,
                              "end "+base_ns,""])
        if not f.is_file() or f.read_text()!=body:f.write_text(body)
    write(root,[mod(last,"Data")],[
        f"def code := {prefix(last)}.code",
        "def row := table code","def mask := word code",
        "theorem mask_eq (j : Nat) : mask j = Census.BitRup.Sparse.bits (row j) := word_eq _ _",
        f"theorem code_{prefix(last)} (i : Nat) (_lo : base ≤ i) (_hi : i < {BASE+count}) :",
        f"    code i = {prefix(last)}.code i := rfl",
        f"theorem row_{prefix(last)} (i : Nat) (_hi : i < {BASE+count}) : row i = table {prefix(last)}.code i := rfl"])
    yield root
    def owned(k):
        n=prefix(k);start=BASE+k*P;stop=BASE+min(count,(k+1)*P)
        fs=forest(k+1);cuts={BASE+(pg+1)*P for pg,_ in fs[:-1]};level=1
        while (k+1)%(1<<level)==0:
            cuts.add(BASE+(k+1-(1<<(level-1)))*P);level+=1
        defs=[n+".code"]+[n+f".block{j}" for j in range(level-1,-1,-1)]
        defs += [f"if_neg (show ¬ i < {b} by omega)" for b in sorted(cuts)]
        return [f"theorem local_{n} (i : Nat) (lo : {start} ≤ i) (hi : i < {stop}) :",
                f"    code i = {n}.localCode (i-{start}) := by",
                f"  rw [code_{n} i (show base ≤ i by unfold base; omega) hi]",
                "  all_goals simp only ["+",".join(defs)+"]"]
    top=root+"Last"
    write(top,[root],owned(last));yield top
    prev=top
    for high in range(last-1,-1,-32):
        low=max(0,high-31);m=root+prefix(low)
        lines=[]
        for k in range(high,low-1,-1):
            n,nx=prefix(k),prefix(k+1); hi=BASE+P*(k+1);nexthi=BASE+min(count,(k+2)*P)
            lines.extend([f"theorem code_{n} (i : Nat) (lo : base ≤ i) (hi : i < {hi}) : code i = {n}.code i :=",
                f"  (code_{nx} i lo (show i < {nexthi} by omega)).trans ({nx}.earlier lo hi)",
                f"theorem row_{n} (i : Nat) (hi : i < {hi}) : row i = table {n}.code i := by",
                "  by_cases h : i < base",
                "  · simp only [row,table,if_pos h]",
                f"  · simp only [row,table,code_{n} i (Nat.le_of_not_lt h) hi]"])
            lines.extend(owned(k))
        write(m,[prev],lines)
        yield m
        prev=m
    write("P25SharedBankAlignment",[prev],[f"#print axioms row_{prefix(0)}","#print axioms mask_eq"])
    yield "P25SharedBankAlignment"

def verify_data(folder,packet,count):
    """Independent readback of the generated balanced packed dictionary."""
    path=packet/"p2_5.rup.xz"
    expected=dict((n,d) for d,n in (line.split() for line in (HERE/"trivial_search_upper.sha256").read_text().splitlines()))
    if sha(path)!=expected[path.name]:raise ValueError("unexpected original CRUP digest")
    stream=Reader(lzma.decompress(path.read_bytes()),b"CRUP1")
    digest=sha256()
    branch=re.compile(r"\(if j < (\d+) then ")
    leaf=re.compile(r"\((\d+), (0x[0-9a-f]+)\)")
    def parse(expr, pos):
        m=branch.match(expr,pos)
        if m:
            l,at=parse(expr,m.end())
            if not expr.startswith(" else ",at): raise ValueError("missing else")
            r,at=parse(expr,at+6)
            if expr[at]!=")": raise ValueError("missing closing branch")
            return (int(m[1]),l,r),at+1
        m=leaf.match(expr,pos)
        if not m: raise ValueError("unrecognized packed leaf")
        return (int(m[1]),int(m[2],16)),m.end()
    for pg in range((count+P-1)//P):
        file=folder/(mod(pg,"Data")+".lean");lines=file.read_text().splitlines()
        start="private def localCodePages (j : Nat) : Nat × Nat := "
        expr,=[line[len(start):] for line in lines if line.startswith(start)]
        tree,end=parse(expr,0)
        if end!=len(expr):raise ValueError("trailing dictionary tokens")
        decoder="def localCode (j : Nat) := let d:=localCodePages (j/16); (d.2 >>> (d.1*(j%16))) % (1 <<< d.1)"
        if decoder not in lines:raise ValueError("changed local decoder")
        for j in range(min(P,count-pg*P)):
            row=stream.seq();stream.seq()
            t=tree
            while len(t)==3:t=t[1] if j//16<t[0] else t[2]
            w,blob=t;value=(blob>>(w*(j%16))) % (1<<w)
            length=value&255;value>>=8
            lits=[(value>>(10*k))&1023 for k in range(length)]
            if lits!=row:raise ValueError(f"signed-list mismatch at absolute ID {BASE+pg*P+j}")
            digest.update(struct.pack("<"+"H"*(1+len(lits)),len(lits),*lits))
    if count==TOTAL and stream.pos!=len(stream.data):raise ValueError("learned stream remainder")
    print(f"Matched {count} ordered learned lists; length-prefixed little-endian uint16 SHA-256 {digest.hexdigest()}",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("output",type=Path)
    p.add_argument("--count",type=int,default=TOTAL);p.add_argument("--prebuilt",type=Path,action="append",default=[])
    p.add_argument("--verify-packet",type=Path,help="read back and compare every signed list from the emitted Lean data")
    p.add_argument("--marked",action="store_true",help="specialize the anchored numerical consequence to original selectors")
    p.add_argument("--anchor",type=int,help="also transport this proved page frontier to the final signed bank")
    p.add_argument("--lean",type=Path,default=LEAN);p.add_argument("--build",action="store_true")
    a=p.parse_args()
    if not(0<a.count<=TOTAL and (a.count%P==0 or a.count==TOTAL)):p.error("invalid immutable page frontier")
    a.output.mkdir(parents=True,exist_ok=True);out=a.output/"olean";state=a.output/"verified"
    if a.build:out.mkdir(exist_ok=True);state.mkdir(exist_ok=True)
    if a.marked and a.anchor is None:p.error("--marked requires --anchor")
    if a.verify_packet:verify_data(a.output,a.verify_packet,a.count)
    for m in emit(a.output,a.count):
        if a.build:build_checked(m,a.output/(m+".lean"),out,a.prebuilt,a.lean,state)
    if a.anchor is not None:
        k=a.anchor;limit=BASE+min(a.count,(k+1)*P)
        if not 0<=k<=(a.count-1)//P:p.error("anchor is outside the data bank")
        m=mod(k,"BankResult")
        path=a.output/(m+".lean")
        path.write_text("\n".join(["import P25SharedBankAlignment","import "+mod(k,"Result"),
            "namespace Census.P25SharedRup.Bank","open Census.BitRup",
            f"theorem boundary_{prefix(k)} (a : Nat → Bool)",
            "    (originals : ∀ i < base, Sparse.Satisfies a (Census.P25UpperChunks.original i)) :",
            f"    ∀ i < {limit}, Sparse.Satisfies a (row i) := by",
            f"  intro i h; rw [row_{prefix(k)} i h]; exact {prefix(k)}.consequence a originals i h",
            f"#print axioms boundary_{prefix(k)}","end Census.P25SharedRup.Bank",""]))
        if a.build:build_checked(m,path,out,a.prebuilt,a.lean,state)
        if a.marked:
            m=mod(k,"BankMarked")
            src=a.output/(m+".lean")
            src.write_text("\n".join(["import "+mod(k,"BankResult"),"import P25UpperOriginal",
                "namespace Census.P25SharedRup.Bank","open Census.BitRup",
                f"theorem selectors_{prefix(k)} (ids : List Nat) (sol : ids ∈ Census.fullSolutions Census.p2_5) :",
                f"    ∀ i < {limit}, Sparse.Satisfies (Census.TrivialMask.mask ids).testBit (row i) :=",
                f"  boundary_{prefix(k)} _ (Census.P25UpperChunks.original_valid ids sol)",
                f"#print axioms selectors_{prefix(k)}","end Census.P25SharedRup.Bank",""]))
            if a.build:build_checked(m,src,out,a.prebuilt,a.lean,state)
