import P14Direct234
import P14Direct3x411x275
import OriginalBranchCounts
import TrivialPositiveP14N29160Positive

namespace Census.P14DirectQuantities
open TrivialPositive TrivialPositiveP14N29160 TrivialMask
attribute [local irreducible] count fullSolutions
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option Elab.async false

theorem chart234 : count p1_4 (2^234)=99 := Nat.le_antisymm P14Direct234.upper
  (singleton_lower 15 234 99 (by decide) sortedRows accepted (by decide +kernel))

def seed64 : List Nat := [3,411,275]
theorem subtree64 : count p1_4 (mask seed64)=64 := by
  apply Nat.le_antisymm P14Direct3x411x275.upper
  have pop : packedCount 15 29160 (laneWord columns 29160 seed64)=64 := by decide +kernel
  have bounds : seed64.all (fun i => decide (i<414))=true := by decide +kernel
  rw [←pop]
  exact packed_branch_lower 15 seed64
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp bounds i hi)) sortedRows accepted

#print axioms chart234
#print axioms subtree64
end Census.P14DirectQuantities
