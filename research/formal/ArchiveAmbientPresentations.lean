import ArchiveAmbient
import EndpointClassification

namespace Census.ArchiveAmbient
open Geometry EndpointRegister RegisterGauge UniversalSite
open EndpointClassification

/-- The geometric model attached to a record actually lies in the range
of the original supplied selector presentations. -/
theorem selected_presentation {p : Problem} (hp : p∈suppliedTables) {ids : List Nat}
    (selected : ids∈fullSolutions p) {e} (ass : assembled p ids=some e)
    (a : Accepted p e) (q : Fin p.n) (ok : Eligible (family hp a q)) :
    ∃ w : Presentation, w.realized = (⟨_,ok⟩ : Tiling) := by
  obtain ⟨u,hu⟩ := List.mem_iff_get.mp hp
  subst p
  obtain ⟨v,hv⟩ := List.mem_iff_get.mp selected
  subst ids
  let w : Presentation := ⟨u,v,q⟩
  have eword : w.word=e := by
    exact congrArg (fun z : Option Nat => z.getD 0) ass
  subst e
  exact ⟨w,rfl⟩

theorem Model.attained {r : ArchiveAnchorArithmetic.Reading} (M : Model r) :
    Quotient.mk ambient (show Tiling from ⟨_,M.elig⟩) ∈ Set.range Presentation.classOf := by
  obtain ⟨w,eq⟩ := selected_presentation M.hp M.original M.assembly M.a M.base M.elig
  exact ⟨w,congrArg (Quotient.mk ambient) eq⟩

#print axioms Model.attained
end Census.ArchiveAmbient
