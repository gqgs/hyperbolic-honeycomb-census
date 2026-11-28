import P05Chart2TwoBranches
import P05Cube2x51x355x385
import OriginalBranchCounts
import TrivialPositiveP05N28354Positive

namespace Census.P05Chart2
open TrivialMask TrivialPositive TrivialPositiveP05N28354
attribute [local irreducible] fullSolutions
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Restrict the already certified distinct accepted columns to a handful of
required charts. No selector acceptance proof is generated here. -/
private theorem lower (seed : List Nat) (k : Nat)
    (bounded : seed.all (fun i => decide (i<p0_5.options.size))=true)
    (pop : packedCount 15 28354 (laneWord columns 28354 seed)=k) :
    k ≤ count p0_5 (mask seed) := by
  have b := packed_branch_lower (p:=p0_5) 15 seed (fun i h =>
    of_decide_eq_true (List.all_eq_true.mp bounded i h)) sortedRows accepted
  rw [pop] at b
  exact b

theorem lower50 : 89 ≤ count p0_5 (2^50 ||| 2^2) :=
  lower [50,2] 89 (by decide +kernel) (by decide +kernel)

theorem lower51 : 100 ≤ count p0_5 (2^51 ||| 2^2) :=
  lower [51,2] 100 (by decide +kernel) (by decide +kernel)

private theorem individual {a b n : Nat} (eq : n=2*(a+b)) (ha : 89≤a) (hb : 100≤b) :
    n≤378 ↔ a≤89 ∧ b≤100 := by omega

theorem upper_iff_pair_bounds : count p0_5 (2^2) ≤ 378 ↔
    count p0_5 (2^50 ||| 2^2) ≤ 89 ∧ count p0_5 (2^51 ||| 2^2) ≤ 100 :=
  individual twoBranches lower50 lower51

/-- Exact bounded original fiber with no hypotheses on a larger census. -/
theorem subcube16 : count p0_5 (mask [2,51,355,385])=16 :=
  Nat.le_antisymm P05UpperRows.P05Cube2x51x355x385.bound
    (lower [2,51,355,385] 16 (by decide +kernel) (by decide +kernel))

#print axioms upper_iff_pair_bounds
#print axioms subcube16
end Census.P05Chart2
