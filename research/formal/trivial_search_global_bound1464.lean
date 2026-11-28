import P25Canonical51844K8SlimPart0052
import trivial_search_global_scoped

namespace Census.TrivialForest.P25Canonical51844K8Slim
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem scoped2209
    (h : TrivialUpperTree.Universal p2_5 (P25SharedRup.table P25SharedRup.P0078.code) 135856) :
    TrivialMask.count p2_5 (TrivialMask.mask D2209) ≤ 1464 :=
  P25Scoped.bound D2209 shape2209 (by decide +kernel) ok2209 h

#print axioms scoped2209
end Census.TrivialForest.P25Canonical51844K8Slim
