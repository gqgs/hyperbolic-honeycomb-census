import trivial_search_branch_values
import TrivialPositiveP25N31912Positive

namespace Census.P25BranchLower
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open TrivialPositive TrivialPositiveP25N31912 TrivialMask

private theorem lower {n : Nat} {seed : List Nat}
    (bounded : seed.all (fun i => decide (i < 366)) = true)
    (value : packedCount 15 31912 (laneWord columns 31912 seed) = n) :
    n ≤ count p2_5 (mask seed) := by
  rw [←value]
  apply packed_branch_lower 15 seed _ sortedRows accepted
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp bounded i hi)

theorem lower1 : 1 ≤ count p2_5 (mask seed1) := lower (by decide +kernel) value1
theorem lower4 : 4 ≤ count p2_5 (mask seed4) := lower (by decide +kernel) value4
theorem lower32 : 32 ≤ count p2_5 (mask seed32) := lower (by decide +kernel) value32
theorem lower80 : 80 ≤ count p2_5 (mask seed80) := lower (by decide +kernel) value80
theorem lower16880 : 16880 ≤ count p2_5 (mask seed16880) := lower (by decide +kernel) value16880
#print axioms lower16880
end Census.P25BranchLower
