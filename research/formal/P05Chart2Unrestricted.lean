import P05Chart2Bounds
import P05Chart2Left
import P05Chart2Right

namespace Census.P05Chart2
open TrivialMask
attribute [local irreducible] fullSolutions
set_option Elab.async false

/-- The two numeric hypotheses use certificate pages for the original
unrestricted endpoint problem. Their lower witnesses are reused unchanged. -/
theorem pair50_exact : count p0_5 (2^50 ||| 2^2)=89 :=
  Nat.le_antisymm DAG.P05Chart2Left.conclusion lower50

theorem pair51_exact : count p0_5 (2^51 ||| 2^2)=100 :=
  Nat.le_antisymm DAG.P05Chart2Right.conclusion lower51

theorem unrestricted : count p0_5 (2^2)=378 := by
  have h := twoBranches
  rw [pair50_exact,pair51_exact] at h
  exact h

#print axioms pair50_exact
#print axioms pair51_exact
#print axioms unrestricted
end Census.P05Chart2
