import P14DirectFourModels

namespace Census.P14NineBounds
open P14DirectSlices P14DirectColumn TrivialMask TrivialPositive TrivialPositiveP14N29160
attribute [local irreducible] fullSolutions count cell
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false

private def checkLower (i j : Nat) : Bool :=
  let ids := [j,i]
  ids.all (fun x => decide (x < 414)) &&
    decide (mask ids = seed i j) &&
    decide (packedCount 15 29160 (laneWord columns 29160 ids) = proposed i j)

private theorem lowerTable : first.all (fun i => unrestrictedColumns.all (checkLower i)) = true := by
  decide +kernel

/-- Count distinct already certified witnesses in each of the nine open fibers. -/
theorem lower {i j : Nat} (hi : i ∈ first) (hj : j ∈ unrestrictedColumns) :
    proposed i j ≤ cell i j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp lowerTable i hi) j hj
  simp only [checkLower, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold cell
  rw [← h.1.2, ← h.2]
  exact packed_branch_lower 15 [j,i]
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)) sortedRows accepted

private theorem sum_le (xs : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem entry_le (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ xs, g x ≤ f x) (cap : (xs.map f).sum ≤ (xs.map g).sum) :
    ∀ x ∈ xs, f x ≤ g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have tail : ∀ x ∈ xs, g x ≤ f x := fun x hx => h x (by simp [hx])
    have ht := sum_le xs g f tail
    simp only [List.map_cons, List.sum_cons] at cap
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · subst x
      omega
    · exact ih tail (by omega) x e

/-- The unrestricted upper holds exactly when all nine original two-chart
counts are at most their respective certified positive witness counts. -/
theorem upper_iff_nine : (fullSolutions p1_4).length ≤ 29160 ↔
    ∀ i ∈ first, ∀ j ∈ unrestrictedColumns, cell i j ≤ proposed i j := by
  refine ⟨?_, P14DirectFourModels.upper_of_nine⟩
  intro cap
  have budget : 592 + (first.map (fun i => (unrestrictedColumns.map (proposed i)).sum)).sum =
      29160 := by decide +kernel
  rw [P14DirectFourModels.full_after_four, ← budget] at cap
  have rows := entry_le first (fun i => (unrestrictedColumns.map (cell i)).sum)
    (fun i => (unrestrictedColumns.map (proposed i)).sum)
    (fun i hi => sum_le _ _ _ (fun _ hj => lower hi hj)) (Nat.le_of_add_le_add_left cap)
  exact fun i hi => entry_le _ _ _ (fun _ hj => lower hi hj) (rows i hi)

#print axioms lower
#print axioms upper_iff_nine
end Census.P14NineBounds
