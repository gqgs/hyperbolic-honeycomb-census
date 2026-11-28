import P14DirectImpossible408S32768
import P14DirectPairFinal

namespace Census.P14DirectColumn
open TrivialMask P14DirectSlices P14DirectPair409 P14DirectTransport
set_option exponentiation.threshold 4096

private theorem zero_or (p : Problem) (m x : Nat) (none : count p m = 0) :
    count p (m ||| x) = 0 := by
  apply zero_of
  intro ids real
  apply (List.countP_eq_zero.mp none ids real.1)
  exact (below_iff _ _).mpr fun i hi =>
    (below_iff _ _).mp real.2 i (by simp [hi])

attribute [local irreducible] count fullSolutions

theorem chart408 : count p1_4 (2^408) = 0 := P14DirectImpossible408S32768.impossible

/-- No original marked selector can choose chart 408, irrespective of its
first-row option or the choices on all other rows. -/
theorem column408 (i : Nat) : cell i 408 = 0 := zero_or p1_4 (2^408) (2^i) chart408

def liveColumns : List Nat := [409,410,411,413]
def unrestrictedColumns : List Nat := [410,411,413]

private theorem remove_zero (f : Nat → Nat → Nat) (n : Nat)
    (h : n = 584 + (first.map (fun i => (otherColumns.map (f i)).sum)).sum +
      2 * (f 2 409 + f 3 409))
    (absent : ∀ i, f i 408 = 0) :
    n = 584 + (first.map (fun i => (unrestrictedColumns.map (f i)).sum)).sum +
      2 * (f 2 409 + f 3 409) := by
  simpa only [first,otherColumns,unrestrictedColumns,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,absent,Nat.zero_add] using h

theorem full_after_column : (fullSolutions p1_4).length =
    584 + (first.map (fun i => (unrestrictedColumns.map (cell i)).sum)).sum +
      2 * (cell 2 409 + cell 3 409) := remove_zero cell _ full_after_pair column408

theorem upper_of_eleven
    (h : ∀ i ∈ first, ∀ j ∈ liveColumns, (i,j) ≠ (1,409) → cell i j ≤ proposed i j) :
    (fullSolutions p1_4).length ≤ 29160 := by
  apply upper_of_fourteen
  intro i hi j hj distinct
  change j ∈ 408 :: liveColumns at hj
  rcases List.mem_cons.mp hj with rfl | member
  · rw [column408]
    exact Nat.zero_le _
  · exact h i hi j member distinct

def feasible : List Nat := [409,410,411,412,413]

private theorem contains {ids : List Nat} {i : Nat} (hit : i ∈ ids) :
    below (2^i) (mask ids) = true := by
  apply (below_iff _ _).mpr
  intro k bit
  have eq : i = k := by simpa [Nat.testBit_two_pow] using bit
  rw [←eq,bit_mask,decide_eq_true_eq]
  exact hit

private def witness : Nat → Nat
  | 409 => 0 | 410 => 296 | 411 => 5816 | 412 => 25132 | 413 => 25428 | _ => 0

private theorem witnessed_bits : feasible.all (fun i =>
    decide (i < p1_4.options.size ∧ witness i < 29160) &&
      TrivialPositive.chosen TrivialPositiveP14N29160.columns (witness i) i) = true := by
  decide +kernel

/-- The last row has exactly five feasible original choices. The positive
direction reuses five individually addressed witnesses from the lower census. -/
theorem last_row_support (i : Nat) (hi : i ∈ second) :
    (∃ ids ∈ fullSolutions p1_4, i ∈ ids) ↔ i ∈ feasible := by
  constructor
  · rintro ⟨ids,real,hit⟩
    change i ∈ 408 :: feasible at hi
    rcases List.mem_cons.mp hi with rfl | yes
    · have no := List.countP_eq_zero.mp
        (show (fullSolutions p1_4).countP (fun xs => below (2^408) (mask xs)) = 0 by
          simpa only [count] using chart408) ids real
      exfalso
      exact no (contains hit)
    · exact yes
  · intro yes
    obtain ⟨bound,bit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp witnessed_bits i yes)
    obtain ⟨optionBound,recordBound⟩ := of_decide_eq_true bound
    obtain ⟨ids,real,perm⟩ := TrivialPositiveP14N29160.accepted (witness i) recordBound
    exact ⟨ids,real,perm.mem_iff.mp (List.mem_filter.mpr ⟨List.mem_range.mpr optionBound,bit⟩)⟩

#print axioms last_row_support
#print axioms chart408
#print axioms column408
#print axioms full_after_column
#print axioms upper_of_eleven
end Census.P14DirectColumn
