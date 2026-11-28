import trivial_search_global_bound1464
import trivial_search_branch_lower1464
import P25TermsP0078Result
import P25UpperOriginal

namespace Census.P25BranchLower
open TrivialMask TrivialForest.P25Canonical51844K8Slim
theorem exact1464 : count p2_5 (mask seed1464) = 1464 :=
  Nat.le_antisymm (scoped2209 (fun ids sol =>
    P25Terms.P0078.consequence (mask ids).testBit (P25UpperChunks.original_valid ids sol))) lower1464
#print axioms exact1464
end Census.P25BranchLower
