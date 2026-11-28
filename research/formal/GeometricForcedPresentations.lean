import ForcedPhysicalOriginal
import EndpointClassification

namespace Census.Geometry.Recovery.ForcedPhysical
open EndpointLanguage.Ten EndpointClassification SiteSphere.ArchiveLink

/-- The two globally forced targets in the original 35-table selector type.
Both tables have one choice at each row. -/
private def waterSelector : Presentation :=
  ⟨⟨33,by decide⟩,⟨0,by decide +kernel⟩,⟨0,by decide⟩⟩
private def alternatingSelector : Presentation :=
  ⟨⟨34,by decide⟩,⟨0,by decide +kernel⟩,⟨0,by decide⟩⟩

theorem selected_waterman {X : Tiling} {o : Point} (ho : site X.val o) (h : IsClass X o 4) :
    ∃ s : Presentation, ambient.r X s.realized := ⟨waterSelector,waterman ho h⟩

theorem selected_alternating {X : Tiling} {o : Point} (ho : site X.val o) (h : IsClass X o 5) :
    ∃ s : Presentation, ambient.r X s.realized := ⟨alternatingSelector,alternating ho h⟩

#print axioms selected_waterman
#print axioms selected_alternating
end Census.Geometry.Recovery.ForcedPhysical
