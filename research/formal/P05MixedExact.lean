import P05MixedUpper
import P05CentralLower

namespace Census.P05Mixed

/-- Exact multiplicity among all original selectors extending the six chart IDs. -/
theorem exact_count : TrivialMask.count p0_5 (TrivialMask.mask [1,347,351,49,95,389]) = 13840 :=
  Nat.le_antisymm originalUpper P05CentralBounds.central_lower

#print axioms exact_count
end Census.P05Mixed
