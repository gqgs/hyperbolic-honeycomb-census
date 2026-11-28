import OriginalBranchCounts
import TrivialPositiveP14N29160Positive
import P14RootZero

namespace Census.P14RootBranches
open TrivialPositive TrivialPositiveP14N29160 TrivialMask

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false


theorem branch1 : 21156 ≤ count p1_4 (2^1) :=
  singleton_lower 15 1 21156 (by decide) sortedRows accepted (by decide +kernel)
theorem branch2 : 4528 ≤ count p1_4 (2^2) :=
  singleton_lower 15 2 4528 (by decide) sortedRows accepted (by decide +kernel)
theorem branch3 : 3476 ≤ count p1_4 (2^3) :=
  singleton_lower 15 3 3476 (by decide) sortedRows accepted (by decide +kernel)

theorem raw_iff_three : (fullSolutions p1_4).length=29160 ↔
    count p1_4 (2^1)≤21156 ∧ count p1_4 (2^2)≤4528 ∧ count p1_4 (2^3)≤3476 :=
  unweighted_three P14RootZero.root_decomposition branch1 branch2 branch3

#print axioms raw_iff_three
end Census.P14RootBranches
