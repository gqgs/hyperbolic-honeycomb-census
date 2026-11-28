import P25SparseListing
import CoverageP25ColumnsCensus

namespace Census.TrivialForest.P25Sparse
open Geometry UniversalSite EndpointRegister RegisterGauge TrivialMask ArchiveAnchorArithmetic

/-- Every realized original selection on the three-cap trivial-subgroup table
belongs to the ambient-isometry range of the named developed families. -/
theorem geometric_of_upper (cap : (fullSolutions p2_5).length ≤ 31912)
    {rows : List Reading} (names : rows.map Reading.name=Archive.records)
    (models : ∀ i : Fin rows.length, ArchiveAmbient.Model (rows.get i))
    {is : List Nat} {e : Nat} (hp : p2_5∈suppliedTables) (a : Accepted p2_5 e)
    (sol : is∈fullSolutions p2_5) (asm : assembled p2_5 is=some e) (u : Fin p2_5.n)
    (elig : Eligible (family hp a u)) :
    Quotient.mk ambient (⟨_,elig⟩ : Tiling) ∈
      Set.range (fun i => Quotient.mk ambient (ArchiveAmbient.tiling models i)) := by
  have raw : mask is∈rawMasks p2_5 := List.mem_map.mpr ⟨is,sol,rfl⟩
  exact CoverageColumns.P25.Iso.geometric names models hp a sol asm u elig
    ((listing_of_upper cap).mem_iff.mp raw)

#print axioms geometric_of_upper
end Census.TrivialForest.P25Sparse
