import P05Chart2Cut
import P05Chart2Pair
import P05RelabelG2

namespace Census.P05Chart2
open TrivialMask EndpointTransport P05Relabel
attribute [local irreducible] fullSolutions
set_option Elab.async false
set_option maxRecDepth 12000

private theorem exchange (i j : Nat) (hi : i<p0_5.options.size) (eq : c2.optionAt 10 i=j) :
    count p0_5 (2^i ||| 2^2) ≤ count p0_5 (2^j ||| 2^2) := by
  have t := compatible2.pair_count_le TrivialChain.p0_5.cleanOptions TrivialChain.p0_5.cleanOptions
    good_p0_5 good_p0_5 i 2 hi (by decide)
  have two : c2.optionAt 10 2=2 := by decide +kernel
  rwa [eq,two] at t

theorem symmetric50 : count p0_5 (2^53 ||| 2^2) = count p0_5 (2^50 ||| 2^2) :=
  Nat.le_antisymm (exchange 53 50 (by decide) (by decide +kernel)) (exchange 50 53 (by decide) (by decide +kernel))
theorem symmetric51 : count p0_5 (2^52 ||| 2^2) = count p0_5 (2^51 ||| 2^2) :=
  Nat.le_antisymm (exchange 52 51 (by decide) (by decide +kernel)) (exchange 51 52 (by decide) (by decide +kernel))

private theorem group {a b c d e m : Nat} (sum : m=a+(b+(c+(d+e)))) (dc : d=c) (eb : e=b) :
    m = a + 2 * b + 2 * c := by omega

theorem firstDecomposition : count p0_5 (2^2) =
    count p0_5 (2^49 ||| 2^2) + 2 * count p0_5 (2^50 ||| 2^2) + 2 * count p0_5 (2^51 ||| 2^2) :=
  group rowTwo symmetric51 symmetric50

#print axioms firstDecomposition
end Census.P05Chart2
