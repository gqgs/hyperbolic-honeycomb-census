import trivial_search_global_transport
import P25Canonical51844K8SlimPart0003

/-! A fully bound subtree inside the complete root's canonical-ID replay prefix. -/
namespace Census.TrivialForest.P25Canonical51844K8Slim
open TrivialMask GlobalCut

theorem canonical150
    (h : TrivialUpperTree.Universal p2_5 (P25SharedRup.table P25SharedRup.P0785.code) 859057) :
    count p2_5 (mask D150) ≤ 80 :=
  upper_of_checked_dictionary good_p2_5 p25schema P25.word D150 shape150 (RawSlim.fromFinal h)
    (P25SharedRup.word_eq _) ok150

#print axioms canonical150
end Census.TrivialForest.P25Canonical51844K8Slim
