import P25Canonical23990K8Part0001
import P25TermsP0072Result
import P25UpperOriginal

namespace Census.TrivialForest.P25Canonical23990K8
open TrivialMask
theorem unconditional : count p2_5 (mask D23990) ≤ 32 :=
  upper (fun ids sol => P25Terms.P0072.consequence (mask ids).testBit (P25UpperChunks.original_valid ids sol))
#print axioms unconditional
end Census.TrivialForest.P25Canonical23990K8
