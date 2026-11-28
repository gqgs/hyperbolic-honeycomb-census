import P05OneRemaining
import P05C3Terminal

namespace Census.P05OriginalCount
attribute [local irreducible] fullSolutions TrivialMask.count

theorem exact_count : (fullSolutions p0_5).length = 28354 :=
  P05OneRemaining.original_iff.mpr P05C3Rup.Word.Terminal.upper

/-- Literal first-row chart multiplicities, including both formerly outstanding uppers. -/
theorem first_row : TrivialMask.count p0_5 (2^1) = 21406 ∧
    TrivialMask.count p0_5 (2^2) = 378 ∧ TrivialMask.count p0_5 (2^3) = 3096 := by
  have h := P05Relabel.raw_iff_three.mp exact_count
  exact ⟨Nat.le_antisymm h.1 P05Relabel.branch1, Nat.le_antisymm h.2.1 P05Relabel.branch2,
    Nat.le_antisymm h.2.2 P05Relabel.branch3⟩

#print axioms exact_count
#print axioms first_row
end Census.P05OriginalCount
