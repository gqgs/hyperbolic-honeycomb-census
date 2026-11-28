import trivial_search_branch_positives
import trivial_search_global_unconditional32

namespace Census.P25BranchLower
open TrivialMask

theorem exact32 : count p2_5 (mask seed32) = 32 :=
  Nat.le_antisymm TrivialForest.P25Canonical23990K8.unconditional lower32
#print axioms exact32

end Census.P25BranchLower
