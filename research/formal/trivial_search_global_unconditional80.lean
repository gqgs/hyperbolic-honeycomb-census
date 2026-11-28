import trivial_search_global_bound80
import P25TermsP0078Result
import P25UpperOriginal

namespace Census.TrivialForest.P25Canonical51844K8Slim
open TrivialMask
theorem unconditional150 : count p2_5 (mask D150) ≤ 80 :=
  bounded150 (fun ids sol => P25Terms.P0078.consequence (mask ids).testBit (P25UpperChunks.original_valid ids sol))
#print axioms unconditional150
end Census.TrivialForest.P25Canonical51844K8Slim
