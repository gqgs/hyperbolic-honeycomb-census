import P05F1x347x351x51Upper
import P05CentralLower

namespace Census.P05Chart1

/-- The count includes every original ordered selector extending the four
required chart IDs, with its multiplicity in `fullSolutions p0_5`. -/
theorem side_exact : TrivialMask.count p0_5 (TrivialMask.mask [1,347,351,51]) = 1364 :=
  Nat.le_antisymm P05F1x347x351x51.originalUpper P05CentralBounds.side_lower

#print axioms side_exact
end Census.P05Chart1
