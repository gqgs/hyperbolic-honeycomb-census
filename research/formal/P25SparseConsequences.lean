import P25SparseListing
import P25SparseRoot
import P25SeedClosed

namespace Census.TrivialForest.P25Sparse
open TrivialPositive TrivialMask TrivialPositiveP25N31912

theorem count_of_inputs (V : Signed) (G : Grafts) : (fullSolutions p2_5).length = 31912 :=
  Nat.le_antisymm (upper V G) countLower

theorem listing_of_inputs (V : Signed) (G : Grafts) : (rawMasks p2_5).Perm (listed p2_5 columns 31912) :=
  listing_of_upper (Nat.le_of_eq (count_of_inputs V G))

theorem counts_of_inputs (V : Signed) (G : Grafts) :
    count p2_5 (mask [365,269,259]) = 24484 ∧
    count p2_5 (mask [270,259]) = 448 ∧ count p2_5 (mask [271,259]) = 2028 := by
  have a := b36719 V G
  have b := b37883 V G
  have c := b41773 V G
  change count p2_5 (mask [365,269,259]) ≤ 24484 at a
  change count p2_5 (mask [270,259]) ≤ 448 at b
  change count p2_5 (mask [271,259]) ≤ 2028 at c
  have eq := P25SeedSym.decomposition
  rw [count_of_inputs V G] at eq
  omega

#print axioms counts_of_inputs
#print axioms listing_of_inputs
end Census.TrivialForest.P25Sparse
