import P25SparseBankSigned
import P25SparseConsequences
import P25SparseGrafts

namespace Census.TrivialForest.P25Sparse
open TrivialPositive TrivialMask TrivialPositiveP25N31912

theorem original_count : (fullSolutions p2_5).length = 31912 :=
  count_of_inputs signed canonicalGrafts

theorem original_listing : (rawMasks p2_5).Perm (listed p2_5 columns 31912) :=
  listing_of_inputs signed canonicalGrafts

theorem canonical_counts :
    count p2_5 (mask [365,269,259]) = 24484 ∧
    count p2_5 (mask [270,259]) = 448 ∧ count p2_5 (mask [271,259]) = 2028 :=
  counts_of_inputs signed canonicalGrafts

#print axioms canonical_counts
#print axioms original_count
#print axioms original_listing
end Census.TrivialForest.P25Sparse
