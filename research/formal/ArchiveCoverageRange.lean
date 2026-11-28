import ArchiveCoverage
import ArchiveAmbientPresentations

/-! A raw selector covered by a named record represents a class of the very
same named-model family, for every choice of its geometric witnesses. -/
namespace Census.ArchiveCoverage
open Geometry UniversalSite EndpointRegister RegisterGauge TrivialMask ArchiveAnchorArithmetic

theorem in_named_range {rows : List Reading} (names : rows.map Reading.name=Archive.records)
    (models : ∀ i : Fin rows.length, ArchiveAmbient.Model (rows.get i))
    {p : Problem} {is : List Nat} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)
    (sol : is∈fullSolutions p) (asm : assembled p is=some e) (u : Fin p.n)
    (elig : Eligible (family hp a u)) (covered : Covered p (mask is)) :
    Quotient.mk ambient (⟨_,elig⟩ : Tiling) ∈
      Set.range (fun i => Quotient.mk ambient (ArchiveAmbient.tiling models i)) := by
  obtain ⟨r,q,member,tag,eqv⟩ := covered
  rw [←names] at member
  obtain ⟨b,hb,br⟩ := List.mem_map.mp member
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  let M := models j
  have eq : q=M.p := Option.some.inj (tag.symm.trans (by simpa [←br] using M.identified))
  subst q
  have rbits : mask M.ids=r.2 := by rw [←br]; exact M.bits
  refine ⟨j,Quotient.sound ?_⟩
  exact ambient.symm (eqv hp M.hp is M.ids e M.e a M.a sol M.original rfl rbits asm M.assembly u M.base)

#print axioms in_named_range
end Census.ArchiveCoverage
