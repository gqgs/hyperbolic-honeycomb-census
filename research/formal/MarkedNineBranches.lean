import MarkedPositiveTotal
import P05RootBranches
import P14RootBranches
import P25RootBranches

namespace Census
open TrivialMask
set_option exponentiation.threshold 512

/-- All 35 original tables, before quotienting by ambient congruence. -/
theorem markedTotal_iff_nine : markedTotal=89868 ↔
    (count p0_5 (2^1)≤21406 ∧ count p0_5 (2^2)≤378 ∧ count p0_5 (2^3)≤3096) ∧
    (count p1_4 (2^1)≤21156 ∧ count p1_4 (2^2)≤4528 ∧ count p1_4 (2^3)≤3476) ∧
    (count p2_5 (2^259)≤26960 ∧ count p2_5 (2^260)≤448 ∧ count p2_5 (2^261)≤2028) := by
  have eq {n m : Nat} (lower : m≤n) : n≤m ↔ n=m := ⟨fun h => Nat.le_antisymm h lower,le_of_eq⟩
  exact markedTotal_exact_iff.trans (and_congr
    ((eq TrivialPositiveP05N28354.countLower).trans P05Relabel.raw_iff_three)
    (and_congr ((eq TrivialPositiveP14N29160.countLower).trans P14RootBranches.raw_iff_three)
      ((eq TrivialPositiveP25N31912.countLower).trans P25Relabel.raw_iff_three)))

#print axioms markedTotal_iff_nine
end Census
