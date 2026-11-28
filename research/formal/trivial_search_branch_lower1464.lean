import trivial_search_branch_positives

namespace Census.P25BranchLower
open TrivialPositive TrivialPositiveP25N31912 TrivialMask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def seed1464 : List Nat := [73,266,252,1,365,269,259]
theorem lower1464 : 1464 ≤ count p2_5 (mask seed1464) := by
  have word : packedCount 15 31912 (laneWord columns 31912 seed1464) = 1464 := by decide +kernel
  rw [←word]
  apply packed_branch_lower 15 seed1464 _ sortedRows accepted
  have h : seed1464.all (fun i => decide (i<366)) = true := by decide +kernel
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
#print axioms lower1464
end Census.P25BranchLower
