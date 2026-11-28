import TrivialPositiveP25N31912Positive
import Batteries.Data.List.Perm

namespace Census.TrivialForest.P25Sparse
open TrivialPositive TrivialMask TrivialPositiveP25N31912

/-- For the original search, an upper bound by the certified positive count
also identifies every original option mask, independently of output order. -/
theorem listing_of_upper (upper : (fullSolutions p2_5).length ≤ 31912) :
    (rawMasks p2_5).Perm (listed p2_5 columns 31912) := by
  have pos := listed_positive accepted
  have sub := List.subperm_of_subset (listed_nodup sortedRows)
    (fun {_} hm => pos _ hm)
  exact (sub.perm_of_length_le (by simpa only [listed,rawMasks,List.length_map,List.length_range]
    using upper)).symm

#print axioms listing_of_upper
end Census.TrivialForest.P25Sparse
