import ArchiveCoverageRange
import ArchiveCoverageSmall

namespace Census.ArchiveCoverage.Small
open Geometry EndpointClassification ArchiveAnchorArithmetic

/-- For all 32 settled tables, the original selector class occurs amongst
the actual named archive models, regardless of their chosen base flags. -/
theorem presentation_range {rows : List Reading} (original : rows.map Reading.name=Archive.records)
    (models : ∀ i : Fin rows.length, ArchiveAmbient.Model (rows.get i)) (w : Presentation)
    (h0 : w.table≠p0_5) (h1 : w.table≠p1_4) (h2 : w.table≠p2_5) :
    w.classOf ∈ Set.range (fun j => Quotient.mk ambient (ArchiveAmbient.tiling models j)) :=
  in_named_range original models w.supplied w.accepted w.member w.assembly w.base w.global.2
    (all_small w.supplied h0 h1 h2 w.member)

#print axioms presentation_range
end Census.ArchiveCoverage.Small
