"""Bind the p0_5 mixed-fiber RUP premises to the original marked solutions."""
import argparse
from hashlib import sha256
from pathlib import Path

from p05_mixed_replay import Bundle, HERE, NAME, compile_serial, load_packet, mask, write
from p05_wide_symmetry import permutations
from three_cap_positive import table_data


def list_code(xs, width):
    if len(xs)>=64 or any(not 0<=x<2**width for x in xs):
        raise ValueError("list exceeds the literal encoding")
    return len(xs)+sum(x<<(6+width*i) for i,x in enumerate(xs))


def lean_list(xs):
    return "["+",".join(map(str,xs))+"]"


def emit(bundle,doc):
    seed=doc["seed"]
    masks=[int(h,16) for h in doc["keys"]]
    keys=[[i for i in range(528) if m>>i&1] for m in masks]
    lookup={m:j for j,m in enumerate(masks)}
    n=len(keys)
    if len(lookup)!=n or n!=13840 or any(mask(xs)!=m for xs,m in zip(keys,masks)):
        raise ValueError("malformed mixed key dictionary")
    pres=[]
    for _,_,perm in permutations(0,5,[1,2]):
        pre=[None]*n
        for i,xs in enumerate(keys):
            j=lookup[mask(perm[t] for t in xs)]
            if pre[j] is not None:raise ValueError("relabeling collision")
            pre[j]=i
        if None in pre:raise ValueError("missing preimage")
        pres.append(pre)
    rows=table_data("p0_5")[-2]
    rowA,rowB=7,1
    facts=doc["facts"];nf=len(facts);b1=nf+n;limit=b1+len(seed)
    inputs=doc["inputs"];ni=len(inputs)
    def ref(r):
        k,j=r
        if k==0 and 0<=j<nf:return j
        if k==1 and 0<=j<n:return nf+j
        if k==2 and j in seed:return b1+seed.index(j)
        raise ValueError("invalid source")
    def field(s,l,items,span=1024,chunk=8):
        return bundle.field(s,l,items,span,chunk)
    keydata=field("KeyData","keyCode",[list_code(xs,10) for xs in keys])
    predata=field("PreData","preWord",[x+(y<<14) for x,y in zip(*pres)],4096,32)
    data=bundle.emit("KeyDefs",[keydata,predata,"P05MixedImages"],[
        "open MixedOrbit",
        "def keys (j : Nat) := let z:=keyCode j; digits 1024 (z%64) (z/64)",
        "def pre (b j : Nat) := if b=1 then preWord j%16384 else preWord j/16384",
        "def seeds : List Nat := "+lean_list(seed),
        "def rowA : List Nat := "+lean_list(rows[rowA]),"def rowB : List Nat := "+lean_list(rows[rowB]),
        "def rowWords : List Nat := "+lean_list(list(map(hex,map(mask,rows)))),
        "theorem rowWords_eq : rowWords=p0_5.rows.map mask := by decide +kernel",
        *[f"theorem {lab}_row : {lab} ∈ p0_5.rows := List.mem_of_getElem? (show p0_5.rows[{pos}]?=some {lab} by decide +kernel)"
            for lab,pos in [("rowA",rowA),("rowB",rowB)]],
        *[f"theorem {lab}_bounded (i : Nat) (h : i∈{lab}) : i<528 := of_decide_eq_true (List.all_eq_true.mp "+
          f"(show {lab}.all (fun t => decide (t<528))=true by decide +kernel) i h)" for lab in ["rowA","rowB"]],
        f"def keyTest (j : Nat) := quickClosed keys {n} pre 1 j && quickClosed keys {n} pre 2 j && DirectTreeUpper.hits rowWords (mask (keys j))"])
    keychk=bundle.checks("Preimages","keyTest",0,n,4,32,data)
    tags=[];cuts=[]
    for k,h,c in facts:
        if k=="canon":
            g,a,q,v,t=h
            tags.append(4*len(cuts)+3)
            cuts.append(g+(a<<3)+(q<<13)+((v+1)<<23)+((t+1)<<33))
        else:
            if k=="clash":tags.append(1)
            elif k=="row":tags.append(4*h)
            elif k=="path":tags.append(4*h+2)
            else:raise ValueError(k)
    rawdata=field("RawData","rawCode",[list_code(c,11) for _,_,c in facts])
    tagdata=field("TagData","tag",tags,2048,16)
    cutdata=field("CutData","cutCode",cuts,1024,16)
    refdata=field("Refs","srcID",[ref(r) for r,_ in inputs],4096,32)
    dead=mask(u^1 for u,_ in doc["units"])
    fdata=bundle.emit("SourceDefs",[data,rawdata,tagdata,cutdata,refdata,NAME+"Masks","P05FastGeometry"],[
        "open MixedOrbit TrivialCompact TrivialChain.p0_5",
        "def raw (j : Nat) := let z:=rawCode j; digits 2048 (z%64) (z/64)",
        "def hint (j : Nat) : Hint := if tag j%4=0 then .row (tag j/4) else if tag j%4=1 then .clash else .polygon (tag j/4)",
        "def letters : Nat → List Nat", *[f"  | {g} => "+lean_list(w) for g,w in enumerate(doc["words"])],"  | _ => []",
        "def cut (j : Nat) : Cut := let z:=cutCode j; let s:=(z/8388608)%1024; "+
          "⟨letters (z%8),(z/8)%1024,(z/8192)%1024,s != 0,s-1,(z/8589934592)%1024-1⟩",
        "def factTest (j : Nat) := if tag j%4=3 then quickCut rowA rowB (mask (raw j)) (cut (tag j/4))"+
          " else P05FastPaths.compact (fun _ => 0) 0 (raw j) (hint j)",
        f"def dead : Nat := {hex(dead)}",
        f"def source (t : Nat) := if t<{nf} then mask (raw t) else if t<{b1} then negative (keys (t-{nf}))"+
         f" else 2^(2*seeds[t-{b1}]!+1)",
        f"def sourceTest (j : Nat) := decide (srcID j<{limit}) && below (source (srcID j)) (word j ||| dead)"])
    ff=bundle.checks("FactChecks","factTest",0,nf,8,16,fdata)
    ss=bundle.checks("SourceChecks","sourceTest",0,ni,16,16,fdata)
    # Keep abstract semantic lemmas independent of expensive numerical check roots.
    model=bundle.emit("Semantic",[fdata],[
        "open MixedOrbit TrivialCompact TrivialChain.p0_5",
        f"theorem source_sound (closed : Closed seeds keys {n}) (m : Nat) (bad : Bad seeds keys {n} m)",
        f"    (maximal : ∀ v, Bad seeds keys {n} v → score rowA rowB v ≤ score rowA rowB m)",
        f"    (facts : ∀ t<{nf},factTest t=true) (t : Nat) (ht : t<{limit}) : Sat m.testBit (source t) := by",
        f"  by_cases orig : t<{nf}","  · rw [source,if_pos orig]",
        "    have pass := facts t orig","    by_cases ordered : tag t%4=3",
        "    · exact cut_sound closed bad rowA rowB rowA_row rowB_row rowA_bounded rowB_bounded maximal _ _ (by simpa only [factTest,if_pos ordered,quickCut_eq] using pass)",
        "    · obtain ⟨ids,member,eq⟩ := List.mem_map.mp bad.real",
        "      rw [←eq,bits_eq (raw t),Sparse.sat_bits]",
        "      apply clause_sound p0_5 cleanOptions good_p0_5 index indexed (fun _ => 0) 0 ids member (fun _ h => by omega) (raw t) (hint t)",
        "      simpa only [factTest,if_neg ordered,P05FastPaths.compact_eq] using pass",
        f"  by_cases key : t<{b1}","  · simp only [source,if_neg orig,if_pos key]","    apply Classical.byContradiction",
        "    exact fun no => bad.missing _ (by omega) (has_neg.mpr no)",
        "  · simp only [source,if_neg orig,if_neg key]",
        f"    let k := seeds[t-{b1}]!","    change Sat m.testBit (2^(2*k+1))","    refine ⟨2*k+1,by simp,?_⟩",
        f"    have members : ∀ j : Fin {len(seed)}, seeds[j.val]! ∈ seeds := by decide +kernel",
        f"    have on := bad.seedOn k (members ⟨t-{b1},by omega⟩)","    simpa [Lit,show (2*k+1)/2=k by omega] using on",
        f"theorem constantFalsified (a : Nat → Bool) (premises : ∀ t<{limit},Sat a (source t)) : ¬ Sat a dead := by",
        "  have d0 := none_zero a",
        *unit_proof(doc["units"],ref),
        f"  exact d{len(doc['units'])}","#print axioms source_sound"])

    # Type-check the logical reduction independently of aggregate tables.
    abstract=bundle.emit("Reduction",[model],[
        "open MixedOrbit",f"theorem closedOf (checked : ∀ j<{n},keyTest j=true) : Closed seeds keys {n} := by",
        "  refine ⟨?_,⟨pre,?_⟩,generator_images⟩","  · intro b","    by_cases h : b=1","    · subst b; decide +kernel",
        "    · have same : MixedOrbit.step b=MixedOrbit.step 2 := by funext i; simp [MixedOrbit.step,generator,h]",
        "      simpa only [seedAt,same] using (show seedAt seeds 2=true by decide +kernel)",
        "  · intro b j hj","    have h2 := (Bool.and_eq_true_iff.mp (checked j hj)).1",
        "    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h2","    rw [quickClosed_eq] at one two","    by_cases h : b=1","    · exact h ▸ one",
        "    · have same : MixedOrbit.step b=MixedOrbit.step 2 := by funext i; simp [MixedOrbit.step,generator,h]",
        "      simpa only [closedAt,pre,same,if_neg h,if_neg (by decide : ¬(2:Nat)=1)] using two",
        f"theorem upperOf (closedKeys : ∀ j<{n},keyTest j=true) (origFacts : ∀ t<{nf},factTest t=true)",
        f"    (inputRows : ∀ t<{ni},sourceTest t=true) (contradiction : ∀ a : Nat → Bool,(∀ t<{ni}, Sat a (word t)) → False) : ",
        f"    count p0_5 (mask seeds) ≤ {n} := by",
        f"  apply FiberComplement.bound good_p0_5 (mask seeds) {n} keys rowWords rowWords_eq",
        "    (fun j hj => (Bool.and_eq_true_iff.mp (closedKeys j hj)).2)",
        "  intro ids h outside",f"  have initial : Bad seeds keys {n} (mask ids) := by",
        "    refine ⟨List.mem_map.mpr ⟨ids,h.1,rfl⟩,?_,?_⟩","    · intro i hi",
        "      exact (below_iff _ _).mp h.2 i (by simpa using hi)",
        "    · exact fun j hj yes => (has_neg.mp yes) (outside j hj)",
        "  obtain ⟨m,bad,maximal⟩ := best initial rowA rowB",
        "  have sources := source_sound (closedOf closedKeys) m bad maximal origFacts",
        "  have falsified := constantFalsified _ sources","  apply contradiction m.testBit","  intro j hj",
        "  obtain ⟨allowed,sub⟩ := Bool.and_eq_true_iff.mp (inputRows j hj)",
        "  exact weaken (sources _ (of_decide_eq_true allowed)) falsified sub","#print axioms upperOf"])
    return bundle.emit("Upper",[abstract,keychk,ff,ss,NAME+"Propagation"],[
        f"theorem originalUpper : count p0_5 (mask seeds) ≤ {n} :=",
        "  upperOf (fun j => keyTest_at j (Nat.zero_le _)) (fun j => factTest_at j (Nat.zero_le _))",
        "    (fun j => sourceTest_at j (Nat.zero_le _)) contradiction","#print axioms originalUpper"])

def unit_proof(units,ref):
    lines=[];prev=0
    for j,(u,r) in enumerate(units,1):
        z=prev|1<<(u^1)
        lines.extend([f"  have d{j} : ¬ Sat a {hex(z)} := by",
            f"    rw [show {hex(z)}={hex(prev)} ||| 2^(flip {u}) from by decide +kernel]",
            f"    exact add_dead (u:={u}) d{j-1} (premises {ref(r)} (by decide)) (by decide +kernel)"])
        prev=z
    return lines


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--dependency",type=Path,action="append",default=[])
    parser.add_argument("--run",action="store_true");parser.add_argument("--resume",action="store_true")
    parser.add_argument("--rss-kib",type=int,default=970000)
    args=parser.parse_args();out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
    doc,_=load_packet();b=Bundle(out);root=emit(b,doc)
    order=["P05MixedOrbit","P05MixedImages",*b.modules]
    write(out/"mixed-semantic-modules.txt","\n".join(order)+"\n")
    inventory=[(out/(m+".lean")) if (out/(m+".lean")).exists() else HERE/(m+".lean") for m in order]
    receipt="".join(sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n" for f in inventory)
    write(out/"mixed-semantic-sources.sha256",receipt)
    print(len(order),"modules",root,sha256(receipt.encode()).hexdigest(),flush=True)
    if args.run:compile_serial(out,order,[p.resolve() for p in args.dependency],args.rss_kib,args.resume)

if __name__=="__main__":main()
