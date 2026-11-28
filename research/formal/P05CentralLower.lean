import P05Chart3Cut
import OriginalBranchCounts
import TrivialPositiveP05N28354Positive
import P05CentralPop

namespace Census.P05CentralBounds
open TrivialMask TrivialPositive TrivialPositiveP05N28354 P05Chart3
attribute [local irreducible] count fullSolutions
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 32768
set_option Elab.async false

def central : List Nat := [1,347,351,49,95,389]
def side : List Nat := [1,347,351,51]

private theorem listed_lower (seed : List Nat) (k : Nat)
    (bounded : seed.all (fun i => decide (i<p0_5.options.size))=true)
    (weight : packedCount 15 28354 (laneWord columns 28354 seed)=k) : k ≤ N seed := by
  have b := packed_branch_lower (p:=p0_5) 15 seed
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp bounded i hi)) sortedRows accepted
  rwa [weight] at b

private theorem centralWord_eq : laneWord columns 28354 central = centralWord := by decide +kernel
theorem central_lower : 13840 ≤ N central :=
  listed_lower central 13840 (by decide +kernel) (by rw [centralWord_eq, centralPop])

private theorem sideWord_eq : laneWord columns 28354 side = sideWord := by decide +kernel
theorem side_lower : 1364 ≤ N side :=
  listed_lower side 1364 (by decide +kernel) (by rw [sideWord_eq, sidePop])

#print axioms central_lower
#print axioms side_lower
end Census.P05CentralBounds
