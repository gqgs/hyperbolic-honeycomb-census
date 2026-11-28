import trivial_search_branch_positives
import trivial_search_global_original_results

namespace Census.P25BranchLower
open TrivialMask

theorem exact1 : count p2_5 (mask seed1) = 1 :=
  Nat.le_antisymm TrivialForest.P25.unconditional_leaf25024 lower1
#print axioms exact1

theorem exact4 : count p2_5 (mask seed4) = 4 :=
  Nat.le_antisymm TrivialForest.P25.unconditional_node11 lower4
#print axioms exact4

end Census.P25BranchLower
