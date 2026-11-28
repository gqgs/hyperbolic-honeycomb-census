import P05RootBySymmetry
import OriginalBranchCounts
import TrivialPositiveP05N28354Positive

namespace Census.P05Relabel
open TrivialPositive TrivialPositiveP05N28354 TrivialMask

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem branch1 : 21406 ≤ count p0_5 (2^1) := singleton_lower 15 1 21406 (by decide) sortedRows accepted (by decide +kernel)
theorem branch2 : 378 ≤ count p0_5 (2^2) := singleton_lower 15 2 378 (by decide) sortedRows accepted (by decide +kernel)
theorem branch3 : 3096 ≤ count p0_5 (2^3) := singleton_lower 15 3 3096 (by decide) sortedRows accepted (by decide +kernel)

/-- Each of the three independent upper bounds is necessary for the
one-cap total. The existing positive columns give the matching lower bounds. -/
theorem raw_iff_three : (fullSolutions p0_5).length=28354 ↔
    count p0_5 (2^1)≤21406 ∧ count p0_5 (2^2)≤378 ∧ count p0_5 (2^3)≤3096 :=
  weighted_three raw_decomposition branch1 branch2 branch3

#print axioms raw_iff_three
end Census.P05Relabel
