import P05Chart3Reduction
import OriginalBranchCounts
import TrivialPositiveP05N28354Positive
namespace Census.P05Chart3
open TrivialMask
attribute [local irreducible] fullSolutions
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false
open TrivialPositive TrivialPositiveP05N28354
private theorem lower (s : List Nat) (k : Nat) (bound : s.all (fun i => decide (i<p0_5.options.size))=true)
    (pop : packedCount 15 28354 (laneWord columns 28354 s)=k) : k≤N s := by
  have h := packed_branch_lower (p:=p0_5) 15 s (fun i hi => of_decide_eq_true (List.all_eq_true.mp bound i hi)) sortedRows accepted
  rwa [pop] at h

theorem lower95 : 2032 ≤ N [95,49,3] := lower _ _ (by decide +kernel) (by decide +kernel)
theorem lower97 : 864 ≤ N [97,49,3] := lower _ _ (by decide +kernel) (by decide +kernel)
theorem lower50 : 100 ≤ N [50,3] := lower _ _ (by decide +kernel) (by decide +kernel)

private theorem arithmetic {n a b c:Nat} (s:n=a+b+2*c) (x:2032≤a) (y:864≤b) (z:100≤c) : n≤3096 ↔ a≤2032 ∧ b≤864 ∧ c≤100 := by omega

theorem upper_iff : N [3] ≤ 3096 ↔ N [95,49,3] ≤ 2032 ∧ N [97,49,3] ≤ 864 ∧ N [50,3] ≤ 100 := arithmetic decomposition lower95 lower97 lower50

#print axioms forced351
#print axioms upper_iff
end Census.P05Chart3
