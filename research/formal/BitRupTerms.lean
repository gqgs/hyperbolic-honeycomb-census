import BitRupSparse

/-! Clauses expressed as functions accepting a denial of each literal.
Generated ordinary proof terms can use a prior clause only with correctly
typed arguments. The Boolean case distinction discharges a unit. -/
namespace Census.BitRup.Terms

def denial (a : Nat → Bool) (l : Nat) := a (l/2) = !(decide (l%2=1))

def Curry (a : Nat → Bool) : List Nat → Prop
  | [] => False
  | l::ls => denial a l → Curry a ls

theorem denial_iff (a : Nat → Bool) (l : Nat) : denial a l ↔ ¬Lit a l := by
  unfold denial Lit
  generalize a (l/2) = x
  generalize decide (l%2=1) = y
  cases x <;> cases y <;> decide

theorem curry_iff (a : Nat → Bool) (ls : List Nat) : Curry a ls ↔ Sparse.Satisfies a ls := by
  induction ls with
  | nil => simp [Curry,Sparse.Satisfies]
  | cons l tail ih =>
    rw [Curry,denial_iff,ih]
    constructor
    · intro h
      by_cases hl : Lit a l
      · exact ⟨l,List.mem_cons_self,hl⟩
      · obtain ⟨k,hk,truth⟩ := h hl
        exact ⟨k,List.mem_cons_of_mem _ hk,truth⟩
    · intro h nl
      obtain ⟨k,hk,truth⟩ := h
      rcases List.mem_cons.mp hk with eq | mem
      · exact False.elim (nl (eq ▸ truth))
      · exact ⟨k,mem,truth⟩

theorem mustTrue {b : Bool} (h : (b=false) → False) : b=true := by
  cases b <;> simp_all

theorem mustFalse {b : Bool} (h : (b=true) → False) : b=false := by
  cases b <;> simp_all

#print axioms curry_iff
end Census.BitRup.Terms
