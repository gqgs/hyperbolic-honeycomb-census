import TrivialPositiveFast

/-! Bit-sliced witnesses for an entire bucket of source selections. At each
flag exactly one chosen target option is active. Every live source record
selects an option with the same projected rank-zero move there. -/
namespace Census.CoverageColumns
open TrivialMask TrivialPositive EndpointPartition

structure Lane where
  target : Nat
  choices : List Nat
deriving Inhabited

def matching (p q : Problem) (h x i k : Nat) := match p.options[i]?, q.options[k]? with
  | some a, some b => a.domain.testBit x && (slot h (slot a.value x) == slot b.value (slot h x))
  | _,_ => false

def disjunction (c : Columns) : List Nat → Nat
  | [] => 0
  | i::rest => c i ||| disjunction c rest

theorem disjunction_bit {c : Columns} {l : List Nat} {j : Nat}
    (ok : (disjunction c l).testBit j=true) : ∃ i∈l, (c i).testBit j=true := by
  induction l with
  | nil => simp [disjunction] at ok
  | cons i is ih =>
    simp only [disjunction,Nat.testBit_or,Bool.or_eq_true] at ok
    rcases ok with atHead|tail
    · exact ⟨i,List.mem_cons_self,atHead⟩
    · obtain ⟨t,mem,bit⟩ := ih tail
      exact ⟨t,List.mem_cons_of_mem _ mem,bit⟩

def test (p q : Problem) (c : Columns) (h bucket : Nat) (targets : List Nat)
    (data : Nat → Lane) (x : Nat) : Bool :=
  let L := data x
  targets.filter (active q (slot h x)) == [L.target] &&
    L.choices.all (fun i => decide (i<p.options.size) && matching p q h x i L.target) &&
    below bucket (disjunction c L.choices)

theorem witness {p q c h bucket targets data x j}
    (pass : test p q c h bucket targets data x=true) (live : bucket.testBit j=true)
    {k : Nat} (member : (mask targets).testBit k=true) (activeAt : active q (slot h x) k=true) :
    ∃ i, (mask (ids p c j)).testBit i=true ∧ matching p q h x i k=true := by
  have km : k ∈ targets := by simpa only [bit_mask,decide_eq_true_eq] using member
  simp only [test,Bool.and_eq_true,beq_iff_eq] at pass
  have contains := List.mem_filter.mpr (And.intro km activeAt)
  rw [pass.1.1,List.mem_singleton] at contains
  obtain ⟨i,mem,bit⟩ := disjunction_bit ((below_iff _ _).mp pass.2 j live)
  have val := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass.1.2 i mem)
  refine ⟨i,?_,contains ▸ val.2⟩
  simpa [ids,chosen,col,bit,of_decide_eq_true val.1]

end Census.CoverageColumns
