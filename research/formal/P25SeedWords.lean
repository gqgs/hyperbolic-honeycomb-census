import P25SeedTransport
import P25SeedG1
import P25RelabelG2
import TrivialMaskTables
import trivial_search_p2_5

namespace Census.P25SeedSym
open EndpointTransport TrivialMask
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def move : List Bool → List Nat → List Nat
  | [], d => d
  | b::bs, d => move bs (d.map (if b then first.optionAt 9 else P25Relabel.c2.optionAt 9))

theorem move_le (word : List Bool) (d : List Nat) :
    count p2_5 (mask d) ≤ count p2_5 (mask (move word d)) := by
  induction word generalizing d with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    cases b
    · exact Nat.le_trans (P25Relabel.compatible2.seed_count_le TrivialChain.p2_5.cleanOptions
        TrivialChain.p2_5.cleanOptions good_p2_5 good_p2_5.toLayout d) (ih _)
    · exact Nat.le_trans (compatible.seed_count_le TrivialChain.p2_5.cleanOptions
        TrivialChain.p2_5.cleanOptions good_p2_5 good_p2_5.toLayout d) (ih _)

theorem replace (word : List Bool) (d e : List Nat)
    (same : mask (move word d)=mask e) : count p2_5 (mask d) ≤ count p2_5 (mask e) :=
  same ▸ move_le word d

#print axioms replace
end Census.P25SeedSym
