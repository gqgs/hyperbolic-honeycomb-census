import P05Chart2Symmetry
import P05Cube2x49

namespace Census.P05Chart2
open TrivialMask
attribute [local irreducible] fullSolutions
set_option Elab.async false

private theorem dropZero {m z a b : Nat} (decomp : m=z+2*a+2*b) (zero : z=0) :
    m=2*(a+b) := by omega

/-- The original chart-2 count has just two independent pair branches. -/
theorem twoBranches : count p0_5 (2^2) =
    2*(count p0_5 (2^50 ||| 2^2) + count p0_5 (2^51 ||| 2^2)) :=
  dropZero firstDecomposition P05UpperRows.P05Cube2x49.excluded

private theorem half {m n : Nat} (eq : m=2*n) : m ≤ 378 ↔ n ≤ 189 := by omega

theorem upper_iff : count p0_5 (2^2) ≤ 378 ↔
    count p0_5 (2^50 ||| 2^2) + count p0_5 (2^51 ||| 2^2) ≤ 189 :=
  half twoBranches

#print axioms twoBranches
#print axioms upper_iff
end Census.P05Chart2
