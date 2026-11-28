import P05TwoSeeds
import P05MixedExact

namespace Census.P05OneRemaining
open TrivialMask P05Chart3 P05CentralBounds
attribute [local irreducible] fullSolutions count

private theorem central_upper : N central ≤ 13840 :=
  @Nat.le_of_eq (N central) 13840 P05Mixed.exact_count

/-- The original one-cap table is exhausted exactly when its chart-3 branch is. -/
theorem original_iff : (fullSolutions p0_5).length = 28354 ↔ N [3] ≤ 3096 :=
  P05TwoSeeds.original_iff.trans ⟨fun h => h.1, fun h => ⟨h, central_upper⟩⟩

#print axioms original_iff
end Census.P05OneRemaining
