import P14Complement1410Upper
import P14NineBounds

namespace Census.P14Fiber1410
open P14DirectSlices
set_option exponentiation.threshold 8192

/-- The count includes every original marking in this two-chart fiber. -/
theorem exact_count : cell 1 410 = 1128 := by
  have lower : 1128 ≤ cell 1 410 :=
    P14NineBounds.lower (i:=1) (j:=410) (by decide) (by decide)
  have upper : cell 1 410 ≤ 1128 := P14Complement1410.originalUpper
  exact Nat.le_antisymm upper lower

/-- Dropping the chart that meets the first row fails the full-candidate test. -/
example : DirectTreeUpper.hits P14Complement1410.rowWords
    (TrivialMask.mask ((P14Complement1410.keys 0).erase 1)) = false := by decide +kernel

/-- The final contradiction cannot cite itself as a conflict. -/
example : BitRup.pass P14Complement1410.word 10 29311 ⟨[],29311⟩ = false := by decide +kernel

#print axioms exact_count
end Census.P14Fiber1410
