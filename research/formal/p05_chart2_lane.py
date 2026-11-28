"""Emit a binary-search copy of the 528 original partial involutions.
Lean verifies every original domain and every packed lane before using this table.
"""
from pathlib import Path
from three_cap_positive import table_data

def emit(out,tree):
    out=Path(out)
    (out/"P05Chart2DAGLane.lean").write_bytes((Path(__file__).resolve().parent/"P05Chart2DAGLane.lean").read_bytes())
    opts=table_data("p0_5")[-1]
    head="import P05Chart2DAGLane\nnamespace Census.P05Chart2.DAG.Lane.Data\nopen TrivialChain.p0_5\nset_option Elab.async false\nset_option maxRecDepth 12000\nset_option maxHeartbeats 0\n"
    defs=[];chunks=[]
    for j in range(0,len(opts),32):
        fn="s"+str(j)
        rows=[(a,f"⟨{hex(d)},{hex(v)}⟩") for a,(d,v) in enumerate(opts[j:j+32],j)]
        defs.append(f"private def {fn} (i : Nat) : Side := {tree(rows,'i')}")
        chunks.append((j,fn+" i"))
    defs.append("def get (i : Nat) : Side := "+tree(chunks,"i"))
    (out/"P05Chart2LaneData.lean").write_text(head+"\n".join(defs)+"\nend Census.P05Chart2.DAG.Lane.Data\n")
    checks=["""private def holds (a n : Nat) := ∀ i, a ≤ i → i < a+n → ok get i=true
private def block (a n : Nat) := (List.range n).all fun j => ok get (a+j)

private theorem ofBlock {a n} (h : block a n=true) : holds a n := by
  intro i lo hi
  have v := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (show i-a<n by omega))
  simpa only [Nat.add_sub_of_le lo] using v

private theorem combine {a n k : Nat} (h : holds a n) (t : holds (a+n) k) : holds a (n+k) := by
  intro i lo hi
  by_cases l : i<a+n
  · exact h i lo l
  · exact t i (by omega) (by omega)
"""]
    parts=[]
    for j in range(0,len(opts),8):
        n=min(8,len(opts)-j);name=f"h{j}_{n}"
        checks.append(f"private theorem {name} : holds {j} {n} := ofBlock (by decide +kernel)")
        parts.append((j,n,name))
    while len(parts)>1:
        nxt=[]
        for j in range(0,len(parts),2):
            a,n,old=parts[j]
            if j+1==len(parts):nxt.append(parts[j]);continue
            b,m,right=parts[j+1];assert b==a+n
            name=f"h{a}_{n+m}";checks.append(f"private theorem {name} : holds {a} {n+m} := combine {old} {right}")
            nxt.append((a,n+m,name))
        parts=nxt
    checks+=["theorem good : Good get := fun i hi => h0_528 i (Nat.zero_le _) hi","#print axioms good"]
    (out/"P05Chart2LaneCert.lean").write_text(head.replace("import P05Chart2DAGLane","import P05Chart2LaneData")+"\n".join(checks)+"\nend Census.P05Chart2.DAG.Lane.Data\n")
    return ["P05Chart2DAGLane","P05Chart2LaneData","P05Chart2LaneCert"]
