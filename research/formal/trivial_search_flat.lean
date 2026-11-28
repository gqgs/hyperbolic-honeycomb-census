import trivial_search_tree

/-! One-layer resolution used by every derived row in the two complete numerical
upper packets. All proposed unit antecedents are checked against the original
conclusion mask, independently. Only the final conflict uses their flipped units. -/
namespace Census.TrivialUpperTree.Flat
open BitRup TrivialMask

structure Proof where
  units : List (Nat × Nat)
  final : Nat
deriving Inhabited

def oppositeMask (hs : List (Nat × Nat)) : Nat :=
  mask (hs.map (fun h => BitRup.flip h.2))

def valid (row : Nat → Nat) (j : Nat) (h : Proof) :=
  h.units.all (fun e => decide (e.1<j) && below (row e.1) (row j ||| 2^e.2)) &&
  decide (h.final<j) && below (row h.final) (row j ||| oppositeMask h.units)

private theorem opposite (a : Nat → Bool) (k : Nat) (h : Lit a k) : ¬Lit a (BitRup.flip k) := by
  have d:=Nat.mod_lt k (by decide : 0<2)
  by_cases ev : k%2=0
  · have div : (k+1)/2=k/2 := by omega
    have md : (k+1)%2=1 := by omega
    simp [Lit,BitRup.flip,ev,div,md] at h ⊢
    simpa using h
  · have div : (k-1)/2=k/2 := by omega
    have md : (k-1)%2=0 := by omega
    have od : k%2=1 := by omega
    simp [Lit,BitRup.flip,div,md,od] at h ⊢
    simpa using h

theorem valid_sound (a : Nat → Bool) (row : Nat → Nat) (j : Nat) (h : Proof)
    (prev : ∀ i<j, Sat a (row i)) (ok : valid row j h=true) : Sat a (row j) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨front,final⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨all,small⟩ := Bool.and_eq_true_iff.mp front
  have units (e : Nat × Nat) (inList : e ∈ h.units) : Lit a e.2 := by
    obtain ⟨idx,within⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all e inList)
    obtain ⟨k,mk,truth⟩ := prev e.1 (of_decide_eq_true idx)
    have bit := (below_iff _ _).mp within k mk
    rw [Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with already | unit
    · exact False.elim (no ⟨k,already,truth⟩)
    · have eq : e.2=k := by simpa [Nat.testBit_two_pow] using unit
      exact eq ▸ truth
  obtain ⟨k,present,truth⟩ := prev h.final (of_decide_eq_true small)
  have bit := (below_iff _ _).mp final k present
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with already | unit
  · exact no ⟨k,already,truth⟩
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp
      (show k ∈ h.units.map (fun x => BitRup.flip x.2) by simpa [oppositeMask] using unit)
    exact opposite a e.2 (units e mem) truth

theorem replay {p : Problem} {clauses : ClauseTable} {first stop : Nat}
    (word : Nat → Nat) (hints : Nat → Proof)
    (aligned : ∀ i<stop, word i = BitRup.Sparse.bits (clauses i))
    (initial : Universal p clauses first)
    (checks : ∀ i, first≤i → i<stop → valid word i (hints i)=true) :
    Universal p clauses stop := by
  intro ids sol i small
  apply (BitRup.Sparse.sat_bits _ _).mp
  rw [←aligned _ small]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : i<first
    · rw [aligned _ small]
      exact (BitRup.Sparse.sat_bits _ _).mpr (initial ids sol i early)
    · exact valid_sound _ _ i _ (fun j hj => ih j hj (Nat.lt_trans hj small))
        (checks i (Nat.le_of_not_lt early) small)

#print axioms valid_sound
#print axioms replay
end Census.TrivialUpperTree.Flat
