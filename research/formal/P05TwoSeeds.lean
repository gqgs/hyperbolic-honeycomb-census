import P05CentralBounds
import P05Chart1SideExact

namespace Census.P05TwoSeeds
open TrivialMask P05Chart3 P05CentralBounds
attribute [local irreducible] count fullSolutions

/-- The two outstanding upper comparisons on literal subsets of the original table. -/
def Bounds : Prop := N [3] ≤ 3096 ∧ N central ≤ 13840

theorem side_upper : N side ≤ 1364 :=
  @Nat.le_of_eq (N side) 1364 P05Chart1.side_exact

theorem three_iff : (N [3] ≤ 3096 ∧ N central ≤ 13840 ∧ N side ≤ 1364) ↔ Bounds :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, side_upper⟩⟩

theorem original_iff : (fullSolutions p0_5).length = 28354 ↔ Bounds :=
  P05CentralBounds.original_iff.trans three_iff

#print axioms original_iff
end Census.P05TwoSeeds
