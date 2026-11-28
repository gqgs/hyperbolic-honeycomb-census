import P14DirectReduced
import P14DirectQuantities
import AnchorCount

namespace Census.P14DirectTransport
open TrivialMask P14DirectQuantities

attribute [local irreducible] count fullSolutions
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem marked_eq (a b : List Nat)
    (ba : a.all (fun i => decide (i < p1_4.options.size)) = true)
    (bb : b.all (fun i => decide (i < p1_4.options.size)) = true)
    (forward : a.map (code.optionAt 9) = b) (back : b.map (code.optionAt 9) = a) :
    count p1_4 (mask a) = count p1_4 (mask b) := by
  have push (xs : List Nat) (bound : xs.all (fun i => decide (i < p1_4.options.size)) = true) :=
    compatible.count_seed_le TrivialChain.p1_4.cleanOptions TrivialChain.p1_4.cleanOptions
      good_p1_4 good_p1_4 xs (fun i hi => of_decide_eq_true (List.all_eq_true.mp bound i hi))
  have l := push a ba
  have r := push b bb
  rw [forward] at l
  rw [back] at r
  exact Nat.le_antisymm l r

theorem chart260 : count p1_4 (2^260) = 99 :=
  (marked_eq [260] [234] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans chart234

theorem chart374 : count p1_4 (2^374) = 27 :=
  (marked_eq [374] [342] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans P14Direct.chart342

#print axioms chart260
#print axioms chart374
end Census.P14DirectTransport
