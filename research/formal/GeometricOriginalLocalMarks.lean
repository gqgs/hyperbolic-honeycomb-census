import GeometricOriginalLocalLinks
import LocalLinkPhysical

namespace Census.Geometry.Recovery.SiteSphere.ArchiveLink
open Machine FanRecognition
/-- A coordinate identification with a particular original archive induces
its literal 336-flag typed marking, for either orientation of the frame. -/
theorem mark_of_class {X : Tiling} {o : Point} {c : Fin 6} (h : IsClass X o c) :
    Nonempty (RootLink.Mark X o (LocalLinkTables.graph c)) := by
  obtain ⟨F,metric,eq⟩ := h
  exact ⟨markOfCoordinates (by simp [LocalLinkTables.Flag]) 0 F F.injective metric (LocalLinkTables.rows c) eq⟩

theorem actual_mark {X : Tiling} {o : Point} (ho : site X.val o) :
    ∃ c : Fin 6, IsClass X o c ∧ Nonempty (RootLink.Mark X o (LocalLinkTables.graph c)) := by
  obtain ⟨c,h,_⟩ := unique_class ho
  exact ⟨c,h,mark_of_class h⟩

#print axioms mark_of_class
#print axioms actual_mark
end Census.Geometry.Recovery.SiteSphere.ArchiveLink
