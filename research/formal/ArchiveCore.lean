import Std
namespace Census.Archive
/-- Sorted distinct witness masks are checked without quadratic pair enumeration. -/
def increasing : List Nat → Bool
  | [] | [_] => true
  | a::b::cs => a < b && increasing (b::cs)

theorem increasing_chain (xs : List Nat) (h : increasing xs = true) : xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b cs =>
      obtain ⟨ab,h'⟩ := Bool.and_eq_true_iff.mp h
      have ab' : a < b := of_decide_eq_true ab
      have tail := ih h'
      apply List.pairwise_cons.mpr
      refine ⟨?_,tail⟩
      intro c hc
      rcases List.mem_cons.mp hc with e|hc
      · simpa [e] using ab'
      · exact Nat.lt_trans ab' ((List.pairwise_cons.mp tail).1 _ hc)

def oneBit (n : Nat) : Bool := n != 0 && (n &&& (n-1)) == 0
def complete (edges : List Nat) (m : Nat) := edges.all fun r => oneBit (r &&& m)
def chiralCount (bad : Nat) (masks : List Nat) := masks.countP fun m => (bad &&& m)==0
end Census.Archive
