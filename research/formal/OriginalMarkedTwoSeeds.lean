import P05TwoSeeds
import P14OriginalCount
import P25SparseOriginal
import MarkedPositiveTotal

namespace Census.OriginalMarkedCensus
attribute [local irreducible] fullSolutions markedTotal

/-- Every other original table has a complete count. -/
theorem total_iff_one : markedTotal = 89868 ↔ (fullSolutions p0_5).length = 28354 :=
  markedTotal_exact_iff.trans
    ⟨fun h => Nat.le_antisymm h.1 TrivialPositiveP05N28354.countLower,
     fun h =>
       ⟨@Nat.le_of_eq (originalMarkedCount p0_5) 28354 h,
        @Nat.le_of_eq (originalMarkedCount p1_4) 29160 P14OriginalCount.exact_count,
        @Nat.le_of_eq (originalMarkedCount p2_5) 31912 TrivialForest.P25Sparse.original_count⟩⟩

theorem total_iff_two_seeds : markedTotal = 89868 ↔ P05TwoSeeds.Bounds :=
  total_iff_one.trans P05TwoSeeds.original_iff

#print axioms total_iff_two_seeds
end Census.OriginalMarkedCensus
