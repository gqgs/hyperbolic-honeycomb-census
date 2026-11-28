"""Check simultaneous unit consequences in a complete upper packet or its committed Lean slice."""
import argparse
import json
import lzma
from pathlib import Path

from trivial_search_check_upper import input_bytes, words, take
from trivial_search_tree_sample import HERE, PACKET, table, lean_list


def encoded(clause):
    return sum(1<<k for k in set(clause))


def unit_row(goal,previous,refs):
    if not refs:
        raise ValueError("missing final antecedent")
    opposites=0
    units=[]
    for j in refs[:-1]:
        if not 0<=j<len(previous):
            raise ValueError("forward chart implication")
        remain=previous[j]&~goal
        if remain.bit_count()!=1:
            raise ValueError("antecedent depends on another learned unit")
        u=remain.bit_length()-1
        units.append((j,u))
        opposites |= 1<<(u^1)
    final=refs[-1]
    if not 0<=final<len(previous) or previous[final]&~(goal|opposites):
        raise ValueError("simultaneous units do not falsify the final row")
    return units,final


def check_packet(name,directory):
    path=directory/name;previous=[]
    with lzma.open(str(path)+".inputs.xz","rt") as src:
        for line in src:
            cl,_,_=json.loads(line)
            previous.append(encoded(2*(abs(i)-1)+int(i>0) for i in cl))
    first=len(previous);hints=0
    it=iter(words(input_bytes(Path(str(path)+".rup")),b"CRUP1"))
    for n in it:
        goal=encoded(take(it) for _ in range(n));refs=[take(it) for _ in range(take(it))]
        unit_row(goal,previous,refs);hints+=len(refs);previous.append(goal)
    print(name,len(previous)-first,"fully simultaneous derivations;",hints,"antecedents")


def sample():
    doc=json.loads(lzma.decompress(PACKET.read_bytes()))
    previous=[encoded(c) for _,c,_,_ in doc["initial"]]
    first=len(previous);proofs=[]
    for _,cl,refs in doc["derived"]:
        goal=encoded(cl)
        unit,fin=unit_row(goal,previous,refs)
        proofs.append("⟨"+lean_list("("+str(j)+","+str(k)+")" for j,k in unit)+","+str(fin)+"⟩")
        previous.append(goal)
    n=len(previous);l=len(doc["tree"]);seed=sum(1<<i for i in doc["tree"][-1][2])
    p=doc["tree"][-1]
    upper=sum(1 for mode,_ in p[-1] if mode==1)
    ns="Census.TrivialUpperTree.FlatSample"
    lines=["import trivial_search_flat","import trivial_search_tree_sample",
           "namespace "+ns,"open TrivialMask TrivialChain.p2_5","set_option maxHeartbeats 0",
           "set_option maxRecDepth 100000","set_option Elab.async false",
           table("word","Nat",list(map(hex,previous)),"0"),table("proof","Flat.Proof",proofs,"⟨[],0⟩"),
           "def agrees (j : Nat) := word j == BitRup.Sparse.bits (P25Sample.row j)",
           f"def supported (j : Nat) := Flat.valid word (j+{first}) (proof j)"]
    roots={}
    for check,lim in (("agrees",n),("supported",len(proofs))):
        todo=[]
        for i in range(0,lim,3):
            k=min(3,lim-i); lab=f"{check}_{i}_{k}"
            lines.append(f"private theorem {lab} : TrivialCompact.segment {check} {i} {k}=true := by decide +kernel")
            todo.append((i,k,lab))
        while len(todo)>1:
            nxt=[]
            for k in range(0,len(todo),2):
                if k+1==len(todo):nxt.append(todo[k]);continue
                i,a,left=todo[k];_,b,right=todo[k+1];lab=f"{check}_{i}_{a+b}"
                lines.extend([f"private theorem {lab} : TrivialCompact.segment {check} {i} {a+b}=true :=",
                              f"  @TrivialCompact.segment_join {check} {i} {a} {b} {left} {right}"])
                nxt.append((i,a+b,lab))
            todo=nxt
        roots[check]=todo[0][2]
    lines += [f"theorem allClauses : Universal problem P25Sample.row {n} := by",
              f"  refine Flat.replay word (fun i => proof (i-{first})) ?_ P25Sample.originalClauses ?_",
              "  · intro i h",
              f"    exact beq_iff_eq.mp (by simpa using List.all_eq_true.mp {roots['agrees']} i (List.mem_range.mpr h) : agrees i=true)",
              "  · intro i lo hi",
              f"    have pass := List.all_eq_true.mp {roots['supported']} (i-{first}) (List.mem_range.mpr (by omega))",
              f"    simpa [supported,show i-{first}+{first}=i by omega] using pass",
              f"theorem upper : count problem {seed} ≤ {upper} := by",
              f"  apply sound good_p2_5 allClauses P25Sample.node {l} _ {l-1} (by decide)",
              "  intro i hi","  simpa using List.all_eq_true.mp P25Sample.checks i (List.mem_range.mpr hi)",
              "#print axioms allClauses","#print axioms upper","end "+ns,""]
    return "\n".join(lines)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--directory",type=Path)
    p.add_argument("--tables",nargs="+",choices=("p2_5","p1_4"),default=["p2_5","p1_4"])
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.directory:
        for name in a.tables:check_packet(name,a.directory)
    else:
        dest=HERE/"trivial_search_flat_sample.lean"
        s=sample()
        if a.check:
            if dest.read_text()!=s:raise ValueError("stale flat sample")
        else:dest.write_text(s)
