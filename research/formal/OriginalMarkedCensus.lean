import P05OriginalCount
import OriginalMarkedTwoSeeds

namespace Census.OriginalMarkedCensus
attribute [local irreducible] fullSolutions markedTotal

theorem exact_total : markedTotal = 89868 :=
  total_iff_one.mpr P05OriginalCount.exact_count

#print axioms exact_total
end Census.OriginalMarkedCensus
