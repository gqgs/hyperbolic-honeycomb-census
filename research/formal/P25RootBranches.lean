import OriginalBranchCounts
import TrivialPositiveP25N31912Positive
import P25RelabelCounts
import trivial_search_global_original_results

namespace Census.P25Relabel
open TrivialPositive TrivialPositiveP25N31912 TrivialMask

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem row_sum {p : Problem} (good : Good p)
    (row : [258,259,260,261,262,263]∈p.rows) (none : count p (2^258)=0)
    (first : count p (2^263)=count p (2^260)) (second : count p (2^262)=count p (2^261)) :
    (fullSolutions p).length=count p (2^259)+2*count p (2^260)+2*count p (2^261) := by
  calc
    (fullSolutions p).length = count p 0 := (root p).symm
    _ = count p (2^258) + (count p (2^259) + (count p (2^260) +
        (count p (2^261) + (count p (2^262) + (count p (2^263) + 0))))) := by
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.or_zero] using
        split_count p good 0 _ row
    _ = _ := by rw [none,first,second]; omega

theorem raw_decomposition : (fullSolutions p2_5).length=
    count p2_5 (2^259)+2*count p2_5 (2^260)+2*count p2_5 (2^261) :=
  row_sum good_p2_5 (List.mem_of_getElem? (show p2_5.rows[14]?=some [258,259,260,261,262,263]
    from by decide +kernel)) TrivialForest.P25.count258 orbit_263_260 orbit_262_261

theorem branch259 : 26960 ≤ count p2_5 (2^259) :=
  singleton_lower 15 259 26960 (by decide) sortedRows accepted (by decide +kernel)
theorem branch260 : 448 ≤ count p2_5 (2^260) :=
  singleton_lower 15 260 448 (by decide) sortedRows accepted (by decide +kernel)
theorem branch261 : 2028 ≤ count p2_5 (2^261) :=
  singleton_lower 15 261 2028 (by decide) sortedRows accepted (by decide +kernel)

theorem raw_iff_three : (fullSolutions p2_5).length=31912 ↔
    count p2_5 (2^259)≤26960 ∧ count p2_5 (2^260)≤448 ∧ count p2_5 (2^261)≤2028 :=
  weighted_three raw_decomposition branch259 branch260 branch261

#print axioms raw_iff_three
end Census.P25Relabel
