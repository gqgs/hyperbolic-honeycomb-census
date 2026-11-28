import P05C3Four
import OriginalBranchCounts
import TrivialPositiveP05N28354Positive

namespace Census.P05C3Rup
open TrivialMask TrivialPositive TrivialPositiveP05N28354
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Both bounds concern the original ordered one-cap selector. The lower
bound uses the existing positive columns; the upper uses the conditional
RUP proof, with one unit of capacity for each complete candidate. -/
theorem exact245x97x49x3 : count p0_5 (mask [245,97,49,3])=4 := by
  apply Nat.le_antisymm Word.P05C3Four.bound245x97x49x3
  have h := packed_branch_lower (p:=p0_5) 15 [245,97,49,3]
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp
      (show [245,97,49,3].all (fun i => decide (i<p0_5.options.size))=true from by decide +kernel) i hi))
    sortedRows accepted
  have pop : packedCount 15 28354 (laneWord columns 28354 [245,97,49,3])=4 := by decide +kernel
  rwa [pop] at h

#print axioms exact245x97x49x3
end Census.P05C3Rup
