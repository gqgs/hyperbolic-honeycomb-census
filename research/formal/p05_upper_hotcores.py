"""Verify a small reusable family of geometric impossibilities and report its
literal coverage of the full row tree. The table and compressed tree are read
directly. The text file of chart indices is an untrusted list of suggestions.
"""
import argparse
from itertools import islice
import lzma
from pathlib import Path
from p05_upper_sample import geometry,close,literal
from three_cap_positive import table_data

HERE=Path(__file__).resolve().parent
TARGET=HERE/"p05_upper_hotcores.txt"
KNOWN={6,16,19}


def encode(q):return sum(1<<i for i in q)


def read():
    data=[list(map(int,l.split())) for l in TARGET.read_text().splitlines()]
    if len(set(tuple(q) for q in data))!=len(data) or any(q!=sorted(set(q)) for q in data):
        raise ValueError("invalid proposed core")
    return data


def pick(profile):
    g=geometry();chosen=[]
    for line in islice(profile.open(),100):
        _,*q=map(int,line.split());ev,m,failed=close(encode(q),g)
        if failed or len(q)==1 and q[0] in KNOWN:chosen.append(q)
    TARGET.write_text("".join(" ".join(map(str,q))+"\n" for q in chosen))


def lean(data):
    g=geometry()
    lines=["import P05UpperReuse","import DeadOptionsP05","namespace Census.P05UpperRows.Hot",
           "open TrivialMask TrivialChain.p0_5",
           "set_option Elab.async false","set_option maxHeartbeats 0","set_option maxRecDepth 100000",
           "set_option exponentiation.threshold 2048","",
           "private theorem no_option {p : Problem} {i : Nat} (absent : ∀ {ids : List Nat}, ids ∈ fullSolutions p → i ∉ ids) :",
           "    count p (2^i) = 0 := by","  apply zero_of p (2^i)","  intro ids h",
           "  have bit := (below_iff (2^i) (mask ids)).mp h.2 i Nat.testBit_two_pow_self",
           "  exact absent (ids := ids) h.1 (by simpa only [bit_mask,decide_eq_true_eq] using bit)","",
           ""]
    for j,q in enumerate(data):
        m=encode(q);ev,final,failure=close(m,g)
        if failure:
            if failure[0]=="clash":
                _,a,b,x=failure;body=f"clash_zero {final} {a} {b} {x} (by decide +kernel)"
            else:
                _,x,route,z=failure
                body=f"missing_zero {final} ⟨{x},{literal(route)},{z}⟩ (by decide +kernel) (by decide +kernel)"
            for original,i,x,route,z in reversed(ev):
                body=f"(close_eq {original} {i} ⟨{x},{literal(route)},{z}⟩ (by decide +kernel) (by decide +kernel)).trans ({body})"
        elif len(q)==1 and q[0] in KNOWN:body=f"no_option (p := problem) (i := {q[0]}) (fun {{ids}} h => Census.DeadOptions.P05.excludes{q[0]} (ids := ids) h)"
        else:raise ValueError("core needs additional row branching")
        lines+=[f"private theorem c{j} : count problem {m} = 0 :=",f"  {body}",""]
    facts="["+",".join(f"⟨{encode(q)},c{j}⟩" for j,q in enumerate(data))+"]"
    lines += [f"def evidence : List {{m : Nat // count problem m = 0}} := {facts}","def cores := evidence.map Subtype.val",
              "theorem excluded : ∀ m ∈ cores, count problem m = 0 := by",
              "  intro m hm","  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp hm","  exact entry.property","",
              "theorem prunes {m seed : Nat} (h : m ∈ cores) (inc : below m seed = true) : count problem seed = 0 :=",
              "  zero_weaken (excluded m h) inc","",
              f"theorem size : cores.length={len(data)} ∧ cores.Nodup := by decide +kernel",
              "#print axioms prunes","end Census.P05UpperRows.Hot"]
    (HERE/"P05UpperHotCores.lean").write_text("\n".join(lines)+"\n")


def coverage(data):
    masks=list(map(encode,data));rows=table_data("p0_5")[-2];bits=[[1<<i for i in r] for r in rows]
    allmask=(1<<528)-1
    buf=lzma.decompress((HERE/"p05_upper_rows.bin.xz").read_bytes())
    pos=nodes=omitted=advertised=early=0
    def walk(seed,pruned):
        nonlocal pos,nodes,omitted,advertised,early
        nodes+=1;r=buf[pos];pos+=1
        if r==30:
            if pruned:raise ValueError("cached core at nonempty terminal")
            return
        width=(len(rows[r])+7)//8;live=int.from_bytes(buf[pos:pos+width],"little");pos+=width
        forbidden=0
        if pruned:forbidden=allmask
        else:
            for core in masks:
                missing=core&~seed
                if not missing:forbidden=allmask;break
                if not missing&(missing-1):forbidden|=missing
        for j,b in enumerate(bits[r]):
            banned=bool(forbidden&b)
            if live>>j&1:
                if banned:
                    advertised+=1
                    if not pruned:early+=1
                walk(seed|b,pruned or banned)
            elif banned:omitted+=1
    walk(0,False)
    if pos!=len(buf):raise ValueError("trailing packet")
    print("cores",len(masks),"nodes",nodes,"omitted immediate branches covered",omitted,
          "advertised zero branches covered",advertised,"first covered advertised branches",early)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--select",type=Path,help="optional frequency-ranked antichain from the cache diagnostic")
    p.add_argument("--lean",action="store_true",help="regenerate the Lean proofs")
    a=p.parse_args()
    if a.select:pick(a.select)
    cores=read()
    if a.lean:lean(cores)
    coverage(cores)
