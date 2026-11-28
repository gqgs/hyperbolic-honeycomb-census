import P25SeedTransport
import P05RootBranches
import P05Chart2Cut
import P05RelabelG2
import P05Cube2x49
import P05Chart2Left
import P05Chart2Right

namespace Census.P05Chart2.Joint
open TrivialMask EndpointTransport P05Relabel
attribute [local irreducible] count fullSolutions
set_option maxRecDepth 12000
set_option Elab.async false

/-- Use the common unbounded seed-transport lemma from the three-cap release
so the one-cap arithmetic and the whole three-cap count can be imported together. -/
private theorem move (a b : List Nat) (ab : a.map (c2.optionAt 10) = b) :
    count p0_5 (mask a) ≤ count p0_5 (mask b) := by
  rw [←ab]
  exact compatible2.seed_count_le TrivialChain.p0_5.cleanOptions TrivialChain.p0_5.cleanOptions
    good_p0_5 good_p0_5.toLayout a

theorem unrestricted : count p0_5 (2^2) = 378 := by
  have move52 : count p0_5 (2^52 ||| 2^2) ≤ count p0_5 (2^51 ||| 2^2) :=
    move [52,2] [51,2] (by decide +kernel)
  have move53 : count p0_5 (2^53 ||| 2^2) ≤ count p0_5 (2^50 ||| 2^2) :=
    move [53,2] [50,2] (by decide +kernel)
  have left : count p0_5 (2^50 ||| 2^2) ≤ 89 := DAG.P05Chart2Left.conclusion
  have right : count p0_5 (2^51 ||| 2^2) ≤ 100 := DAG.P05Chart2Right.conclusion
  have zero : count p0_5 (2^49 ||| 2^2) = 0 := P05UpperRows.P05Cube2x49.excluded
  have partition := rowTwo
  exact Nat.le_antisymm (by omega) P05Relabel.branch2

#print axioms unrestricted
end Census.P05Chart2.Joint
