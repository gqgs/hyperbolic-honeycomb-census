import P25SeedRoot
import trivial_search_global_original_results

namespace Census.P25SeedSym
open TrivialMask

theorem decomposition : (fullSolutions p2_5).length =
    count p2_5 (mask [365,269,259])+3*count p2_5 (mask [270,259])+3*count p2_5 (mask [271,259]) := by
  apply raw_three_inside
  simpa only [mask,PositiveSearch.optionMask,Nat.or_zero] using TrivialForest.P25.count258

#print axioms decomposition
end Census.P25SeedSym
