"""Incremental p2_5 CRUP1 proof with absolute antecedents and imported learned intervals.

All generated data names are independent of the requested final frontier.
See bit_rup_absolute.md for the source-only recipe and theorem boundary.
"""
import argparse
from pathlib import Path
import lzma
import json
from bit_rup_coprime import dictionary
from bit_rup_slice import sha
from bit_rup_branch import build
from trivial_search_check_upper import words, take

HERE = Path(__file__).resolve().parent
P = 1024
BASE = 54960
LEAN = HERE.parent/"lean-4.24.0-linux"/"bin"/"lean"
NS = "Census.P25UpperChunks"
OPTS = ["set_option maxRecDepth 150000","set_option maxHeartbeats 0"]
OPEN = "open Census Census.BitRup Census.TrivialMask Census.TrivialCompact Census.TrivialChain.p2_5"
def name(p): return f"C{p:04}"
def module(p, suffix): return "UpperAbsolute"+name(p)+suffix
def pu(raw):
    if len(raw)>=256 or any(not 0<=k<732 for k in raw):
        raise ValueError("signed clause exceeds the three-cap encoding")
    return len(raw)+256*sum(k<<(10*i) for i,k in enumerate(raw))
def bits(raw): return sum(1<<k for k in set(raw))

def load(path, count):
    digests={n:h for h,n in (s.split() for s in (HERE/"trivial_search_upper.sha256").read_text().splitlines())}
    names=["p2_5.inputs.xz","p2_5.rup.xz"]
    for f in names:
        if sha(path/f)!=digests[f]: raise ValueError("wrong input digest: "+f)
    orig=[]; tags=[]; masks=[]; seen=set()
    with lzma.open(path/names[0],"rt") as src:
        for line in src:
            xs,t,h=json.loads(line)
            raw=[2*(abs(k)-1)+int(k>0) for k in xs]
            m=bits(raw)
            if m in seen: continue
            seen.add(m);orig.append(raw);masks.append(m)
            tags.append({"row":4*h,"clash":1,"path":4*h+2}[t])
    if len(orig)!=BASE: raise ValueError("unexpected original dictionary")
    stream=words(lzma.decompress((path/names[1]).read_bytes()),b"CRUP1")
    pages=[]; hints=[]; rawrows=[]; uses=set(); hintcount=0
    for j in range(count):
        raw=[take(stream) for _ in range(take(stream))]
        hs=[take(stream) for _ in range(take(stream))]
        if not hs or any(r>=BASE+j for r in hs): raise ValueError("invalid earlier reference")
        D=bits(raw); f=D; encoded=0
        for k,prior in enumerate(hs[:-1]):
            diff=masks[prior] & ~D
            if diff<=0 or diff&(diff-1): raise ValueError("nonunit")
            literal=diff.bit_length()-1
            code=prior*1024+literal
            if code>=1<<32: raise ValueError("hint field overflow")
            encoded+=code<<(32*k);f|=1<<(literal^1)
        if masks[hs[-1]] & ~f: raise ValueError("no conflict")
        if len(hs)>256: raise ValueError("hint length overflow")
        masks.append(D);rawrows.append(raw);hintcount+=len(hs)
        hints.append((len(hs)-1+256*encoded,hs[-1]))
        uses.update(i for i in hs if i<BASE)
        if len(rawrows)==P or j+1==count:
            pages.append((rawrows,hints,sorted(uses),hintcount));rawrows=[];hints=[];uses=set();hintcount=0
    return orig,tags,pages

def generate(output, directory, count, signed=True):
    output.mkdir(parents=True,exist_ok=True)
    orig,tags,pages=load(directory,count)
    numeric=[];semantic=[];data=[]; conditional=[]
    def out(p,suffix,imports,content):
        m=module(p,suffix)
        lines=[*("import "+i for i in imports),"import trivial_search_p2_5","",f"namespace {NS}.{name(p)}",OPEN,*OPTS,*content,f"end {NS}.{name(p)}",""]
        f=output/(m+".lean")
        source="\n".join(lines)
        if not f.exists() or f.read_text()!=source: f.write_text(source)
        return m
    def blocks(p,suffix,imp,test,lo,hi,width,per):
        mods=[];spans=[(j,min(width,hi-j),suffix.lower()+str(j)) for j in range(lo,hi,width)]
        for n,k in enumerate(range(0,len(spans),per)):
            mods.append(out(p,suffix+f"{n:03}",[imp],[
                f"theorem {th} : Lanes.segment {test} {i} {w} = true := by decide +kernel" for i,w,th in spans[k:k+per]]))
        joins=[]
        while len(spans)>1:
            nxt=[]
            for k in range(0,len(spans),2):
                i,n,a=spans[k]
                if k+1==len(spans):nxt.append(spans[k]);continue
                j,m,b=spans[k+1]; assert i+n==j
                th=f"{suffix}Sum{i}_{n+m}";nxt.append((i,n+m,th))
                joins.append(f"theorem {th} : Lanes.segment {test} {i} {n+m} = true := Lanes.segment_join {test} {i} {n} {m} {a} {b}")
            spans=nxt
        return mods,joins,spans[0][2]
    for p,(rows,hints,src,nh) in enumerate(pages):
        lo=BASE+p*P; end=lo+len(rows)
        prev=None if not p else name(p-1)+".row"
        dv=out(p,"Learn",["BitRupAbsolute"]+([module(p-1,"Learn")] if p else []),[
            *dictionary("rowCode",list(map(pu,rows)),stringify=hex,size=32),
            "def current (j : Nat) : List Nat := decode (rowCode j)",
            ("def row (j : Nat) : List Nat := current (j-54960)" if p==0 else f"def row := append {prev} current {lo}"),
            *([f"theorem earlier {{j : Nat}} (h : j<{lo}) : row j = {prev} j := if_pos h"] if p else [])])
        data.append(dv)
        if p==0:
            if len(rows)!=1024:raise ValueError("bootstrap requires the released 1024-row prefix")
            pilot=out(p,"Bridge",[dv,"UpperSelectorConsequences"],[
                "def same (j : Nat) := row (54960+j) == BitRup.UpperFlatPilot.raw (1385+j)"])
            ms,js,th=blocks(p,"Identity",pilot,"same",0,1024,32,4)
            root=out(p,"Proof",ms, [*js,
                "theorem learned_valid (ids : List Nat) (sol : ids ∈ fullSolutions problem) (i : Nat)",
                "    (lo : 54960 ≤ i) (hi : i<55984) : Sparse.Satisfies (mask ids).testBit (row i) := by",
                f"  have e := Lanes.segment_at same 1024 (i-54960) {th} (by omega)",
                "  have eq := beq_iff_eq.mp e",
                "  have cancel : 54960+(i-54960)=i := by omega",
                "  rw [cancel] at eq; rw [eq]",
                "  exact BitRup.UpperFlatPilot.fullSelectors ids sol _ (by omega)",
                "#print axioms learned_valid"])
            numeric.extend([pilot,*ms,root]); conditional.append(root);semantic.append(root)
            continue
        kbits=max(1,len(src).bit_length()); kmask=(1<<kbits)-1
        packed=[0]*((BASE+127)//128)
        for pos,j in enumerate(src): packed[j//128]|=(pos+1)<<(kbits*(j%128))
        keyd=out(p,"SourceKeys",[dv], [*dictionary("keyPage",packed,stringify=hex,size=16),
            *dictionary("sourceID",src,stringify=hex,size=32),
            f"def key (j : Nat) := ((keyPage (j/128) >>> ({kbits}*(j%128))) &&& {kmask}) - 1",
            f"def known := ticket {len(src)} sourceID key"])
        srcd=out(p,"SourceRows",[keyd],[
            *dictionary("signedCode",[pu(orig[j]) for j in src],stringify=hex,size=32),
            *dictionary("factCode",[tags[j] for j in src],stringify=hex,size=32),
            "def signed (i : Nat) := decode (signedCode i)",
            "def source (j : Nat) := signed (key j)",
            "def hint (j : Nat) : Hint := let k := factCode j; match k%4 with",
            "  | 0 => .row (k/4) | 1 => .clash | _ => .polygon (k/4)"])
        hs=out(p,"Hints",[srcd],[
            *dictionary("hints",hints,t="Nat × Nat",default="(0,0)",stringify=lambda pair:f"({hex(pair[0])},{pair[1]})",size=16),
            f"def entry (j : Nat) := hints (j-{lo})",
            "def working := work 54960 known source row",
            "def step (j : Nat) := check 54960 j known working entry"])
        data.extend([keyd,srcd,hs])
        ms,js,th=blocks(p,"Num",hs,"step",lo,end,12,3)
        nr=out(p,"Numerical",ms, [*js,
            f"theorem extend (a : Nat → Bool) (sourceOK : ∀ i < 54960, known i=true → Sparse.Satisfies a (source i))",
            f"    (past : ∀ i, 54960 ≤ i → i < {lo} → Sparse.Satisfies a ({prev} i)) :",
            f"    ∀ i, 54960 ≤ i → i < {end} → Sparse.Satisfies a (row i) := by",
            f"  apply run a 54960 {lo} {len(rows)} (by decide) known source row entry sourceOK",
            "  · intro i lo hi; rw [earlier hi]; exact past i lo hi",f"  · exact {th}",
            "#print axioms extend"])
        numeric.extend([*ms,nr])
        al=out(p,"AlignData",[srcd,"P25UpperOriginalData"],[
            "def orderedMatch (j : Nat) := signed j == original (sourceID j)"])
        am,aj,at=blocks(p,"Align",al,"orderedMatch",0,len(src),32,4)
        ordermod=out(p,"Aligned",am,[*aj,
            "theorem source_eq (i : Nat) (present : known i=true) : source i = original i := by",
            "  have h : key i < "+str(len(src))+" ∧ sourceID (key i)=i := of_decide_eq_true present",
            f"  have ht := Lanes.segment_at orderedMatch {len(src)} (key i) {at} h.1",
            "  have he : signed (key i) = original (sourceID (key i)) := beq_iff_eq.mp ht",
            "  simpa only [source,h.2] using he"])
        last_cond=module(p-1,"Conditional") if p>1 else module(0,"Proof")
        past=(name(p-1)+".from_originals ids sol initial") if p>1 else (name(0)+".learned_valid ids sol")
        cond=out(p,"Conditional",[ordermod,nr,last_cond],[
            "theorem from_originals (ids : List Nat) (sol : ids ∈ fullSolutions problem)",
            "    (initial : ∀ i < 54960, Sparse.Satisfies (mask ids).testBit (original i)) :",
            f"    ∀ i, 54960 ≤ i → i < {end} → Sparse.Satisfies (mask ids).testBit (row i) := by",
            "  apply extend _ _ ("+past+")",
            "  intro i small present; rw [source_eq i present]; exact initial i small",
            "#print axioms from_originals"])
        conditional.extend([al,*am,ordermod,cond])
        sm=out(p,"Semantic",[srcd,"trivial_search_compact","trivial_search_p2_5","TrivialMaskTables"],[
            "def originalOK (j : Nat) := TrivialCompact.check problem index (fun _ => 0) 0 (signed j) (hint j)"])
        sc,sj,st=blocks(p,"Original",sm,"originalOK",0,len(src),3,4)
        sr=out(p,"Proof",[nr,module(p-1,"Proof"),*sc], [*sj,
            "theorem originals (ids : List Nat) (sol : ids ∈ fullSolutions problem) :",
            "    ∀ i < 54960, known i=true → Sparse.Satisfies (mask ids).testBit (source i) := by",
            "  intro i _ use; have inside := (of_decide_eq_true use).1",
            f"  exact clause_sound problem cleanOptions good_p2_5 index indexed (fun _ => 0) 0 ids sol",
            f"    (fun _ h => by omega) (signed (key i)) (hint (key i)) (Lanes.segment_at originalOK {len(src)} _ {st} inside)",
            f"theorem learned_valid (ids : List Nat) (sol : ids ∈ fullSolutions problem) :",
            f"    ∀ i, 54960 ≤ i → i < {end} → Sparse.Satisfies (mask ids).testBit (row i) :=",
            f"  extend _ (originals ids sol) ({name(p-1)}.learned_valid ids sol)",
            "#print axioms learned_valid"])
        semantic.extend([sm,*sc,sr])
        print(f"{name(p)} [{lo},{end}): {len(src)} original sources, {nh} absolute references",flush=True)
    if len(pages)>1:
        last=len(pages)-1
        cond=module(last,"Conditional")
        def alias(path, extra, text):
            code="\n".join(["import "+cond,*extra,"namespace Census.P25UpperChunks",OPEN,
                *text,"end Census.P25UpperChunks",""])
            f=output/(path+".lean")
            if not f.exists() or f.read_text()!=code: f.write_text(code)
            return path
        front=alias("P25UpperChunkFrontier",[],[
            f"def row (i : Nat) := if i<54960 then original i else {name(last)}.row i",
            f"theorem from_originals (ids : List Nat) (sol : ids ∈ fullSolutions problem)",
            "    (initial : ∀ i < 54960, Sparse.Satisfies (mask ids).testBit (original i)) :",
            f"    ∀ i < {BASE+count}, Sparse.Satisfies (mask ids).testBit (row i) := by",
            "  intro i hi; by_cases early : i<54960",
            "  · simpa only [row,if_pos early] using initial i early",
            f"  · simpa only [row,if_neg early] using {name(last)}.from_originals ids sol initial i (by omega) hi",
            "#print axioms from_originals"])
        root=alias("P25UpperChunkProved",["import "+front,"import "+module(last,"Proof")],[
            "theorem learned_valid (ids : List Nat) (sol : ids ∈ fullSolutions problem) (i : Nat)",
            f"    (lo : 54960 ≤ i) (hi : i < {BASE+count}) : Sparse.Satisfies (mask ids).testBit (row i) := by",
            f"  simpa only [row, if_neg (Nat.not_lt.mpr lo)] using {name(last)}.learned_valid ids sol i lo hi",
            "#print axioms learned_valid"])
        conditional.append(front)
        semantic.append(root)
    return data,numeric,conditional,semantic

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output",type=Path)
    cli.add_argument("--directory",type=Path,required=True)
    cli.add_argument("--count",type=int,default=2048)
    cli.add_argument("--prebuilt",type=Path,action="append",default=[])
    cli.add_argument("--lean",type=Path,default=LEAN)
    cli.add_argument("--build",action="store_true")
    cli.add_argument("--stage",choices=("numeric","all"),default="all")
    cli.add_argument("--resume",action="store_true",help="reuse artifacts already built from these immutable inputs")
    a=cli.parse_args()
    if a.count<1024 or a.count>804097: cli.error("supported frontier is between 1024 and 804097")
    groups=generate(a.output,a.directory,a.count)
    if not a.build:return
    out=a.output/"olean"
    paths=[*a.prebuilt]
    if not (a.resume and (out/"BitRupAbsolute.olean").is_file()):
        build(a.lean,HERE/"BitRupAbsolute.lean",out,1120,paths)
    checked=set()
    for mod in [*groups[0],*groups[1],*groups[2],*(groups[3] if a.stage=="all" else [])]:
        if mod in checked: continue
        checked.add(mod)
        f=a.output/(mod+".lean"); artifact=out/(mod+".olean")
        if a.resume and artifact.is_file() and artifact.stat().st_mtime>=f.stat().st_mtime:continue
        build(a.lean,f,out,1120,paths)

if __name__=="__main__": main()
