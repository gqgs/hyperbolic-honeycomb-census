import P25SparseZero
import trivial_search_global_scoped
import P25Canonical51844K8SlimPart0000
import P25Canonical51844K8SlimPart0589

namespace Census.TrivialForest.P25Sparse
open TrivialMask P25Canonical51844K8Slim

theorem lowFirst (h : LowBank) : count p2_5 (mask [266,251,1,365,269,259]) ≤ 4 :=
  P25Scoped.bound D13 shape13 (by decide +kernel) ok13 h

theorem lowEdge (h : LowBank) : count p2_5 (mask [267,252,1,365,269,259]) ≤ 636 :=
  P25Scoped.bound D24862 shape24862 (by decide +kernel) ok24862 h

#print axioms lowEdge
end Census.TrivialForest.P25Sparse
