import P14Direct1x409Src16384
import trivial_search_branch_lower
import TrivialPositiveP14N29160Positive
import P14DirectSlices

namespace Census.P14DirectPair409
open TrivialMask TrivialPositive TrivialPositiveP14N29160 P14DirectSlices
attribute [local irreducible] count fullSolutions
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option Elab.async false

/-- Exact number of original adjacent-two-cap markings containing both of the
two specified options. No chart choices in the other rows are prescribed. -/
theorem exact292 : cell 1 409 = 292 := by
  apply Nat.le_antisymm P14Direct1x409Src16384.upper
  let ids := [409, 1]
  have bounds : ids.all (fun i => decide (i < 414)) = true := by decide +kernel
  have pop : packedCount 15 29160 (laneWord columns 29160 ids) = 292 := by decide +kernel
  have target : mask ids = seed 1 409 := by decide +kernel
  change 292 ≤ count p1_4 (seed 1 409)
  rw [←target, ←pop]
  exact packed_branch_lower 15 ids
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp bounds i hi)) sortedRows accepted

#print axioms exact292
end Census.P14DirectPair409
