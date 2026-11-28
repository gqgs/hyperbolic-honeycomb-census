import ArchiveGeometricConverse
import OriginalResidualCoverage

namespace Census.ArchiveAmbient.Certified
open Geometry EndpointClassification

/-- Only original raw selectors for these two tables remain to be assigned. -/
def CoversTwo : Prop :=
  ∀ r : RawChoice, r.atZero.table = p0_5 ∨ r.atZero.table = p1_4 →
    ∃ i : Position, ambientClass i = r.atZero.classOf

theorem covers_two_iff : AllOriginalNamed ↔ CoversTwo :=
  ArchiveCoverage.all_iff_two ArchiveAnchorArithmetic.Packet.original model

theorem full_iff_two : CensusClaim ↔ CoversTwo :=
  full_iff_original_named.trans covers_two_iff

theorem proper_iff_two : OrientedCensusClaim ↔ CoversTwo :=
  proper_iff_original_named.trans covers_two_iff

/-- A finite flag-machine comparison for every raw selector in the two remaining tables. -/
theorem two_iff_compare (f : Position → Presentation)
    (witness : ∀ i, (f i).classOf = ambientClass i) :
    CoversTwo ↔ ∀ r : RawChoice, r.atZero.table = p0_5 ∨ r.atZero.table = p1_4 →
      ∃ i, r.atZero.compare (f i) = true := by
  constructor
  · intro all r hard
    obtain ⟨i,hit⟩ := all r hard
    exact ⟨i,(Presentation.compare_iff _ _).mpr (Quotient.exact (hit.symm.trans (witness i).symm))⟩
  · intro all r hard
    obtain ⟨i,hit⟩ := all r hard
    exact ⟨i,(witness i).symm.trans (Quotient.sound (ambient.symm ((Presentation.compare_iff _ _).mp hit)))⟩

#print axioms full_iff_two
#print axioms proper_iff_two
#print axioms two_iff_compare
end Census.ArchiveAmbient.Certified
