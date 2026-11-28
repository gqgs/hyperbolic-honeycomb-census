"""Emit exact packed-range checks and symbolic lookup transport for already proven regions."""
import argparse
from pathlib import Path
import re

BASE=54960
PAGE=1024
CAP=24864
LIMIT=135856


def windows(page):
    lo=0
    n=page+1
    while n:
        length=1<<(n.bit_length()-1)
        yield lo,lo+length-1,length.bit_length()-1
        lo+=length
        n-=length


def route(page,slot,end,k,prefix):
    defs=[f"{prefix}.P{page:04}.code"]
    choices=[]
    forest=list(windows(page))
    for j,(lo,top,h) in enumerate(forest):
        if j<len(forest)-1:
            choices.append((BASE+PAGE*(top+1),slot<=top))
        if slot<=top:break
    while (top,h)!=(end,k):
        if h==0:raise ValueError("interval not a subtree of canonical routing")
        defs.append(f"{prefix}.P{top:04}.block{h}")
        middle=top+1-(1<<(h-1))
        choices.append((BASE+PAGE*middle,slot<middle))
        if slot<middle:top=middle-1
        h-=1
    return defs,choices


def simp_route(defs,comparisons):
    rules=list(defs)
    for b,flag in comparisons:
        rules.append(f"if_pos (show i<{b} by omega)" if flag else f"if_neg (show ¬i<{b} by omega)")
    return "by simp only ["+",".join(rules)+"]"


def generate(projected,output):
    output.mkdir(parents=True,exist_ok=True)
    line=next(l for l in (projected/"P25ForestWords.lean").read_text().splitlines() if "let packed :=" in l)
    expr=re.sub(r"\bbin(\d+)",r"P25.bin\1",line.split(":=",1)[1].strip()).replace("(id/8)","block")
    start=["import P25ForestWords","import trivial_search_global_lanes",
        "namespace Census.TrivialForest.PackedRange","open Census.BitRup.Lanes",
        "set_option maxHeartbeats 0","set_option maxRecDepth 100000","set_option Elab.async false",
        "def packetBlock (block : Nat) :=\n  let page := block/128\n  "+expr,
        "theorem word_eq (i j : Nat) : P25.word i j = ((packetBlock (i/8) >>> (46*((i%8)*30+j))) % 70368744177664) := by",
        "  have E : (i/8)/128 = i/1024 := by rw [Nat.div_div_eq_div_mul]",
        "  simp only [P25.word,packetBlock,E]",
        "def pass (j : Nat) := (Lanes.blocked (packetBlock j) == 0)"]
    (output/"P25ForestPackedBase.lean").write_text("\n".join(start+["end Census.TrivialForest.PackedRange",""]))
    blocks=[]
    for k in range(0,CAP//8,128):
        cnt=min(128,CAP//8-k)
        blocks.append((k,cnt))
    proofs=[]
    for begin in range(0,len(blocks),8):
        name=f"P25ForestPackedCheck{begin//8:02}"
        ls=["import P25ForestPackedBase","namespace Census.TrivialForest.PackedRange","open Census.BitRup.Lanes",
            "set_option maxHeartbeats 0","set_option maxRecDepth 100000","set_option Elab.async false"]
        for k,n in blocks[begin:begin+8]:
            ls.append(f"theorem pass{k} : segment pass {k} {n}=true := by decide +kernel")
        (output/(name+".lean")).write_text("\n".join([*ls,"end Census.TrivialForest.PackedRange",""]))
        proofs.append(name)
    ls=["import "+m for m in proofs]+["namespace Census.TrivialForest.PackedRange","open Census.BitRup.Lanes"]
    leaves=[(a,b,f"pass{a}") for a,b in blocks]
    while len(leaves)>1:
        new=[]
        for j in range(0,len(leaves),2):
            a,b,x=leaves[j]
            if j+1==len(leaves):new.append((a,b,x));continue
            c,d,y=leaves[j+1]
            if a+b!=c:raise ValueError("nonadjacent range")
            label=f"joined{a}_{b+d}"
            ls.append(f"theorem {label} : segment pass {a} {b+d}=true := segment_join pass {a} {b} {d} {x} {y}")
            new.append((a,b+d,label))
        leaves=new
    ls.extend([f"theorem cap : ∀ j<{CAP}, ∀ k<30, P25.word j k/64%1048576-1<{LIMIT} := by",
        "  intro j hj k hk","  have sz : j%8*30+k<240 := by omega",
        f"  have ok := segment_at pass 3108 (j/8) {leaves[0][2]} (by omega : j/8<3108)",
        "  rw [word_eq]","  exact Lanes.field_bound _ _ sz (beq_iff_eq.mp ok)",
        "#print axioms cap","end Census.TrivialForest.PackedRange",""])
    (output/"P25ForestPackedRange.lean").write_text("\n".join(ls))
    (output/"P25ForestPacked.modules").write_text("\n".join(["P25ForestPackedBase",*proofs,"P25ForestPackedRange"])+"\n")
    lowpage=(LIMIT-BASE)//PAGE-1
    assert lowpage==78
    slim="Census.TrivialForest.RawSlim"
    raw="Census.P25SharedRup"
    lines=["import P25ForestSlimP0785Data","import P25ForestSlimP0079Eq","import BitRupShared",
           f"namespace {slim}","set_option maxHeartbeats 0","set_option maxRecDepth 100000",
           f"theorem prefix_code (i : Nat) (hi : i<{LIMIT}) : P0785.code i = {raw}.P{lowpage:04}.code i := by"]
    rules=list(windows(lowpage))
    def branch(idx,indent):
        lo,end,k=rules[idx]
        nonlast=idx<len(rules)-1
        if nonlast: lines.append(indent+f"by_cases cut{idx} : i<{BASE+PAGE*(end+1)}")
        pre=indent+("· " if nonlast else "")
        a,ac=route(785,lo,end,k,slim)
        b,bc=route(lowpage,lo,end,k,raw)
        lines.append(pre+"calc")
        pad=indent+("    " if nonlast else "  ")
        lines.append(pad+f"_ = {slim}.P{end:04}.block{k} i := "+simp_route(a,ac))
        lines.append(pad+f"_ = {raw}.P{end:04}.block{k} i := Eq.e{end}_{k} i")
        lines.append(pad+"_ = _ := ("+simp_route(b,bc)+f" : {raw}.P{lowpage:04}.code i = {raw}.P{end:04}.block{k} i).symm")
        if nonlast:
            lines.append(indent+"·");branch(idx+1,indent+"  ")
    branch(0,"  ")
    lines.extend([f"theorem prefix_mask (i : Nat) (hi : i<{LIMIT}) : {raw}.word P0785.code i = "+
        f"Census.BitRup.Sparse.bits ({raw}.table {raw}.P{lowpage:04}.code i) := by",
        f"  rw [{raw}.word_eq]",f"  by_cases h : i<{raw}.base",
        f"  · simp [{raw}.table,h]",f"  · simp [{raw}.table,h,prefix_code i hi]",
        "#print axioms prefix_mask",f"end {slim}",""])
    (output/"P25ForestPrefixMask.lean").write_text("\n".join(lines))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("projected",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    generate(a.projected,a.output)
