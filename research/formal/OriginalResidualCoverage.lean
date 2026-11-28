import ArchiveCoverageSmallRange
import P25SparseOriginalGeometry
import EndpointRawChoice

namespace Census.ArchiveCoverage
open Geometry EndpointClassification EndpointRegister RegisterGauge UniversalSite ArchiveAnchorArithmetic

private theorem three_range {rows : List Reading} (names : rows.map Reading.name = Archive.records)
    (models : ∀ i : Fin rows.length, ArchiveAmbient.Model (rows.get i))
    {p : Problem} (three : p = p2_5) {ids : List Nat} {e : Nat}
    (hp : p ∈ suppliedTables) (a : Accepted p e) (sol : ids ∈ fullSolutions p)
    (asm : assembled p ids = some e) (q : Fin p.n) (elig : Eligible (family hp a q)) :
    Quotient.mk ambient (⟨_,elig⟩ : Tiling) ∈
      Set.range (fun i => Quotient.mk ambient (ArchiveAmbient.tiling models i)) := by
  subst p
  exact TrivialForest.P25Sparse.original_geometric names models hp a sol asm q elig

/-- The 32 small tables and the unrestricted three-cap trivial stabilizer have
complete original counts and class assignments. This covers any base flag. -/
theorem settled_range {rows : List Reading} (names : rows.map Reading.name = Archive.records)
    (models : ∀ i : Fin rows.length, ArchiveAmbient.Model (rows.get i))
    (s : Presentation) (h0 : s.table ≠ p0_5) (h1 : s.table ≠ p1_4) :
    s.classOf ∈ Set.range (fun i => Quotient.mk ambient (ArchiveAmbient.tiling models i)) := by
  by_cases h2 : s.table = p2_5
  · exact three_range names models h2 s.supplied s.accepted s.member s.assembly s.base s.global.2
  · exact Small.presentation_range names models s h0 h1 h2

/-- Both remaining tests use one base flag on each raw original selection. -/
theorem all_iff_two {rows : List Reading} (names : rows.map Reading.name = Archive.records)
    (models : ∀ i : Fin rows.length, ArchiveAmbient.Model (rows.get i)) :
    (∀ s : Presentation, s.classOf ∈ Set.range (fun i => Quotient.mk ambient (ArchiveAmbient.tiling models i))) ↔
    (∀ r : RawChoice, r.atZero.table = p0_5 ∨ r.atZero.table = p1_4 →
      r.atZero.classOf ∈ Set.range (fun i => Quotient.mk ambient (ArchiveAmbient.tiling models i))) := by
  constructor
  · exact fun all r _ => all r.atZero
  · intro hard s
    let r := RawChoice.forget s
    rw [← RawChoice.same_class s]
    by_cases h0 : r.atZero.table = p0_5
    · exact hard r (Or.inl h0)
    by_cases h1 : r.atZero.table = p1_4
    · exact hard r (Or.inr h1)
    exact settled_range names models r.atZero h0 h1

#print axioms settled_range
#print axioms all_iff_two
end Census.ArchiveCoverage
