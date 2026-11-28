"""Regenerate a kernel proof of the original two-chart multiplicity upper bound."""
import argparse
from hashlib import sha256
import json
import lzma
import re
from pathlib import Path
from archive_positive import compile_modules, write
from bit_rup_shared import packfun, tree
from p25_original_check import joined

HERE=Path(__file__).resolve().parent
NAME="P14Complement1410"
NS="Census."+NAME
PACKET="bc36e419322b9df5d108f15167e9ae0506eb00de3cc77c0a4c38e6c94efd6b63"
BASE=67557

def mask(xs):
    return sum(1<<i for i in set(xs))

def generation(out,doc):
    modules=[]
    def emit(suffix,imports,lines):
        m=NAME+suffix
        code="\n".join([*("import "+x for x in imports),"", "namespace "+NS,
            "open BitRup BitRup.Lanes TrivialMask FiberComplement",
            "set_option maxHeartbeats 0","set_option maxRecDepth 180000",
            "set_option exponentiation.threshold 8192","set_option Elab.async false",
            *lines,"end "+NS,""])
        write(out/(m+".lean"),code);modules.append(m);return m
    def splitfield(suffix,label,items,span,chunk=12):
        if not items:
            return emit(suffix,["FiberComplement","BitRupAbsolute"],[f"def {label} (_ : Nat) : Nat := 0"])
        parts=[]
        for i in range(0,len(items),span):
            local=label+str(i//span)
            parts.append((emit(suffix+str(i//span),["FiberComplement","BitRupAbsolute"],packfun(local,items[i:i+span],chunk)),local))
        calls=[f"{lab} (i%{span})" for _,lab in parts]
        combined=tree(calls,"(i/"+str(span)+")")
        return emit(suffix,[m for m,_ in parts],[f"def {label} (i : Nat) := {combined}"])
    init,learned=doc["inputs"],doc["learned"];first=len(init);stop=first+len(learned)
    rows=[mask(c) for _,c in init]+[mask(c) for c,_,_ in learned]
    masks=splitfield("Masks","word",rows,1024,8)
    semantics=[]; steps=[];regions=[]
    for page in range(0,len(learned),96):
        block=learned[page:page+96];lo=first+page
        tag=str(page//96)
        width=26
        if any((ref<<10|lit)>=1<<width for _,us,_ in block for ref,lit in us): raise ValueError("hint width")
        hintwords=[sum((ref<<10|lit)<<(width*j) for j,(ref,lit) in enumerate(us)) for _,us,_ in block]
        shape=[len(us)+(f<<10) for _,us,f in block]
        if any(len(us)>=1024 for _,us,_ in block): raise ValueError("hint count width")
        defs=packfun("payload"+tag,hintwords,2)+packfun("shape"+tag,shape,8)
        defs += [f"def cert{tag} (j : Nat) : Step := let k:=j-{lo}; let s:=shape{tag} k; " +
                 f"⟨digits {1<<width} (s%1024) (payload{tag} k), s/1024⟩",
                 f"def test{tag} (j : Nat) := BitRup.pass word 10 j (cert{tag} j)"]
        tests=[];spans=[]
        for j in range(lo,lo+len(block),8):
            ct=min(8,lo+len(block)-j);a=f"ok{j}"
            tests.append(f"private theorem {a} : segment test{tag} {j} {ct}=true := by decide +kernel")
            spans.append((j,ct,a))
        js,th=joined("test"+tag,spans,"proof"+tag+"J")
        testmod=emit("Steps"+tag,[masks],[*defs,*tests,*js,
            f"theorem steps{tag} {{i : Nat}} (lo : {lo}≤i) (hi : i<{lo+len(block)}) :",
            f"    ∃ h : Step, BitRup.pass word 10 i h=true :=",
            f"  ⟨cert{tag} i,P25UpperChunks.checkedAt test{tag} {lo} {len(block)} i lo hi {th}⟩"])
        steps.append(testmod);regions.append((lo,len(block),"steps"+tag))
    def branches(reg):
        if len(reg)==1:
            return [f"exact {reg[0][2]} lb ub"]
        mid=len(reg)//2;top=reg[mid][0]
        lhs=branches(reg[:mid]);rhs=branches(reg[mid:])
        return [f"by_cases cut : i < {top}","· have ub := cut",*["  "+s for s in lhs],
            f"· have lb : {top} ≤ i := Nat.le_of_not_gt cut",*["  "+s for s in rhs]]
    root=emit("Proof",steps,[
        f"theorem propagation (a : Nat → Bool) (source : ∀ i < {first}, Sat a (word i)) : False := by",
        f"  have all (i : Nat) (ub : i < {stop}) : Sat a (word i) := by",
        "    induction i using Nat.strongRecOn with","    | ind i ih =>",f"      by_cases orig : i < {first}",
        "      · exact source i orig",
        f"      have lb : {first} ≤ i := Nat.le_of_not_gt orig",
        "      have choosing : ∃ w : Step, BitRup.pass word 10 i w=true := by",
        *["        "+line for line in branches(regions)],"      obtain ⟨s,hs⟩ := choosing",
        "      exact BitRup.learned a word 10 i s hs (fun k h => ih k h (Nat.lt_trans h ub))",
        f"  have final := all {stop-1} (by decide)",
        f"  rw [show word {stop-1}=0 from by decide +kernel] at final",
        "  exact none_zero a final","#print axioms propagation"])
    return modules,root,emit,splitfield

def semantic(doc,emit,splitfield,propagation):
    from three_cap_positive import table_data
    keys=doc["keys"];extra=doc["extra"];fixed=doc["units"];init=doc["inputs"]
    seed=doc["seed"];seedmask=mask(seed);n=len(keys);ne=len(extra)
    b1=BASE+ne;b2=b1+len(seed);limit=b2+n
    def ref(t):
        tag,j=t
        if tag==0:return j
        if tag==1:return BASE+j
        if tag==2:return b1+seed.index(j)
        if tag==3:return b2+j
        raise ValueError("bad source tag")
    def packed_list(xs):
        if len(xs)>63 or any(x>=1024 for x in xs):raise ValueError("bad packed list")
        return len(xs)+sum(x<<(6+10*j) for j,x in enumerate(xs))
    names=splitfield("KeyData","keyCode",list(map(packed_list,keys)),512,8)
    literals=splitfield("ExtraData","extraCode",[packed_list(c) for _,_,c in extra],512,8)
    refs=splitfield("Refs","srcID",[ref(t) for t,c in init],4096,64)
    dead=mask([u^1 for u,_ in fixed]);rows=list(map(mask,table_data("p1_4")[-2]))
    data=emit("Sources",[names,literals,refs,NAME+"Masks","P14UpperOriginalData",
        "trivial_search_p1_4","TrivialMaskTables"],[
        "open TrivialCompact TrivialChain.p1_4",
        *(packfun("extraTag",[0 if k=="clash" else h+1 for k,h,c in extra]) if ne else ["def extraTag (_ : Nat) : Nat := 0"]),
        "def unpack (code : Nat) := digits 1024 (code%64) (code/64)",
        "def keys (i : Nat) := unpack (keyCode i)","def extraRow (i : Nat) := unpack (extraCode i)",
        "def extraHint (i : Nat) : Hint := if extraTag i=0 then .clash else .row (extraTag i-1)",
        f"def seed : Nat := {seedmask}",
        "def seeds : List Nat := ["+",".join(map(str,seed))+"]",
        f"def dead : Nat := {hex(dead)}",
        "def rowWords : List Nat := ["+",".join(map(hex,rows))+"]",
        "theorem rowWords_eq : rowWords=p1_4.rows.map mask := by decide +kernel",
        f"def source (t : Nat) := if t < {BASE} then mask (P14UpperChunks.original t)",
        f"  else if t < {b1} then mask (extraRow (t-{BASE}))",
        f"  else if t < {b2} then 2^(2*seeds[t-{b1}]!+1) else negative (keys (t-{b2}))",
        f"def sourceTest (i : Nat) := decide (srcID i < {limit}) && below (source (srcID i)) (word i ||| dead)",
        "def hitsAt (i : Nat) := DirectTreeUpper.hits rowWords (mask (keys i))",
        "def extraAt (i : Nat) := check p1_4 index (fun _ => 0) 0 (extraRow i) (extraHint i)"])
    def checks(label,f,count,batch,per):
        if count == 0:
            return emit(label,[data],[f"theorem {f}_all (i : Nat) (h : i<0) : {f} i=true := by omega"])
        spans=[];imports=[]
        for k in range(0,count,batch*per):
            lines=[]
            for j in range(k,min(count,k+batch*per),batch):
                w=min(batch,count-j);n=label+str(j)
                lines.append(f"theorem {n} : segment {f} {j} {w}=true := by decide +kernel")
                spans.append((j,w,n))
            imports.append(emit(label+"B"+str(k),[data],lines))
        js,th=joined(f,spans,label+"sum")
        return emit(label,imports,[*js,f"theorem {f}_all (i : Nat) (h : i<{count}) : {f} i=true :=",
                             f"  segment_at {f} {count} i {th} h"])
    hs=checks("KeyHits","hitsAt",n,16,8)
    ex=checks("Extra","extraAt",ne,8,8)
    st=checks("SourceCheck","sourceTest",len(init),16,16)
    part=[
        "open TrivialCompact TrivialChain.p1_4",
        f"theorem source_sound (ids : List Nat) (inside : Subproblem p1_4 seed ids)",
        f"    (outside : ∀ j < {n}, Sat (mask ids).testBit (negative (keys j))) (t : Nat) (h : t < {limit}) :",
        "    Sat (mask ids).testBit (source t) := by",
        f"  by_cases orig : t < {BASE}",
        "  · rw [source,if_pos orig,bits_eq (P14UpperChunks.original t),Sparse.sat_bits]",
        "    exact P14UpperChunks.original_valid ids inside.1 t orig",
        f"  by_cases ext : t < {b1}",
        f"  · simp only [source,if_neg orig,if_pos ext,bits_eq (extraRow (t-{BASE})),Sparse.sat_bits]",
        f"    exact clause_sound p1_4 cleanOptions good_p1_4 index indexed (fun _ => 0) 0 ids inside.1",
        f"      (fun _ h => by omega) (extraRow (t-{BASE})) (extraHint (t-{BASE})) (extraAt_all _ (by omega))",
        f"  by_cases chosen : t < {b2}",
        "  · simp only [source,if_neg orig,if_neg ext,if_pos chosen]",
        "    apply seed_lit inside",
        f"    have table : ∀ j : Fin {len(seed)}, seed.testBit (seeds[j.val]!) = true := by decide +kernel",
        f"    exact table ⟨t-{b1},by omega⟩",
        "  · simp only [source,if_neg orig,if_neg ext,if_neg chosen]",
        "    exact outside _ (by omega)",
        f"theorem constantFalsified (a : Nat → Bool) (premises : ∀ t < {limit}, Sat a (source t)) : ¬ Sat a dead := by",
        "  have d0 := none_zero a"]
    previous=0
    for j,(u,t) in enumerate(fixed,1):
        nxt=previous|1<<(u^1);k=ref(t)
        part.extend([f"  have d{j} : ¬ Sat a {hex(nxt)} := by",
            f"    rw [show {hex(nxt)} = {hex(previous)} ||| 2^(flip {u}) from by decide +kernel]",
            f"    exact add_dead (u:={u}) d{j-1} (premises {k} (by decide)) (by decide +kernel)"])
        previous=nxt
    if previous!=dead:raise ValueError("constant state mismatch")
    part+= [f"  exact d{len(fixed)}",
        f"theorem originalUpper : count p1_4 seed ≤ {n} := by",
        f"  apply FiberComplement.bound good_p1_4 seed {n} keys rowWords rowWords_eq hitsAt_all",
        "  intro ids h out",
        "  have valid := source_sound ids h out",
        "  have prior := constantFalsified _ valid",
        "  apply propagation (mask ids).testBit",
        "  intro j hj",
        "  obtain ⟨allowed,sub⟩ := Bool.and_eq_true_iff.mp (sourceTest_all j hj)",
        "  exact weaken (valid _ (of_decide_eq_true allowed)) prior sub",
        "#print axioms originalUpper"]
    return emit("Upper",[hs,ex,st,propagation,"P14UpperOriginal"],part)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--dependency",action="append",type=Path,default=[])
    p.add_argument("--resume",action="store_true")
    p.add_argument("--run",action="store_true")
    p.add_argument("--steps-only",action="store_true")
    p.add_argument("--packet",type=Path,default=HERE/"p14_fiber_1410.json.xz")
    p.add_argument("--sha256",help="expected packet digest when replaying another p1_4 fiber")
    p.add_argument("--exact",action="store_true",help="join the (1,410) upper and the existing lower bound")
    p.add_argument("--join-rss-kib",type=int,default=1850000)
    p.add_argument("--rss-kib",type=int,default=970000)
    a=p.parse_args();out=a.output.resolve();out.mkdir(exist_ok=True,parents=True)
    raw=a.packet.read_bytes()
    if sha256(raw).hexdigest()!=(a.sha256 or PACKET):raise ValueError("incorrect branch packet")
    doc=json.loads(lzma.decompress(raw))
    if any(i not in range(414) for i in doc["seed"]):raise ValueError("option outside table")
    if any(k not in ("row","clash") for k,h,c in doc["extra"]):raise ValueError("unexpected geometric source")
    global NAME,NS
    if doc["seed"]!=[1,410]:
        NAME="P14ComplementC"+("x".join(map(str,doc["seed"])) or "Root")
        NS="Census."+NAME
    if a.exact and (a.steps_only or doc["seed"]!=[1,410]):
        p.error("--exact requires the complete (1,410) certificate")
    modules,root,emit,splitfield=generation(out,doc)
    if not a.steps_only:
        root=semantic(doc,emit,splitfield,root)
    write(out/"fiber-modules.txt","\n".join(modules)+"\n")
    manifest="".join(sha256((out/(m+".lean")).read_bytes()).hexdigest()+"  "+m+".lean\n" for m in sorted(modules))
    write(out/"fiber-complement-sources.sha256",manifest)
    print(len(modules),"generated sources, manifest",sha256(manifest.encode()).hexdigest(),flush=True)
    if a.run:
        deps=[d.resolve() for d in a.dependency]
        local={"BitRupAbsolute","FiberComplement",*modules}
        order=[]
        seen=set()
        def require(mod):
            if mod in seen or mod.split(".")[0] in {"Init","Lean","Std"}:
                return
            seen.add(mod)
            rel=Path(*mod.split(".")).with_suffix(".olean")
            if mod not in local and any((d/rel).is_file() for d in deps):
                return
            if mod in {"P14UpperOriginal","P14UpperOriginalData"} and not (out/rel).is_file():
                raise FileNotFoundError(f"pass the checked signed input bank using --dependency ({mod})")
            source=next((d/rel.with_suffix(".lean") for d in (out,HERE,*deps)
                         if (d/rel.with_suffix(".lean")).is_file()),None)
            if source is None:
                raise FileNotFoundError(f"missing {mod}; provide its generated source or checked object")
            for dep in re.findall(r"^import (\S+)$",source.read_text(),re.M):
                require(dep)
            order.append(mod)
        for mod in ["BitRupAbsolute","FiberComplement",*modules]:
            require(mod)
        compile_modules(out,HERE,order,deps,a.rss_kib,a.resume,source_dirs=deps)
        if a.exact:
            compile_modules(out,HERE,["P14Fiber1410Exact"],deps,a.join_rss_kib,a.resume)
if __name__=="__main__":main()
