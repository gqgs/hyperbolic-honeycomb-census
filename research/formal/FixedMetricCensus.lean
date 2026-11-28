import ArchiveCensusTwoBounds
import OriginalMarkedCensus

namespace Census.Geometry
attribute [local irreducible] fullSolutions markedTotal ambient oriented

/-- Full and orientation-preserving ambient congruence on all eligible tilings
of the curvature −1 Klein ball by the three fixed metric solids. -/
theorem fixed_metric_census :
    Nonempty (Quotient ambient ≃ Fin 10242) ∧ Nonempty (Quotient oriented ≃ Fin 10612) :=
  ArchiveAmbient.Certified.counts_of_raw_upper
    (@Nat.le_of_eq markedTotal 89868 OriginalMarkedCensus.exact_total)

#print axioms fixed_metric_census
end Census.Geometry
