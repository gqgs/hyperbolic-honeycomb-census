import P05Chart2Bounds
import P05Chart2Right

namespace Census.P05Chart2.RightCheckpoint
open TrivialMask
attribute [local irreducible] fullSolutions
theorem exact100 : count p0_5 (2^51 ||| 2^2)=100 :=
  Nat.le_antisymm DAG.P05Chart2Right.conclusion P05Chart2.lower51
#print axioms exact100
end Census.P05Chart2.RightCheckpoint
