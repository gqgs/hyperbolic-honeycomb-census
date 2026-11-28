import P25SparseOriginal
import P25ArchiveUpper

namespace Census.TrivialForest.P25Sparse
open Geometry UniversalSite EndpointRegister RegisterGauge TrivialMask ArchiveAnchorArithmetic

/-- Every realized original selection on the three-cap trivial-subgroup table
belongs to the ambient-isometry range of the named developed families. -/
theorem original_geometric {rows : List Reading} (names : rows.map Reading.name=Archive.records)
    (models : ∀ i : Fin rows.length, ArchiveAmbient.Model (rows.get i))
    {is : List Nat} {e : Nat} (hp : p2_5∈suppliedTables) (a : Accepted p2_5 e)
    (sol : is∈fullSolutions p2_5) (asm : assembled p2_5 is=some e) (u : Fin p2_5.n)
    (elig : Eligible (family hp a u)) :
    Quotient.mk ambient (⟨_,elig⟩ : Tiling) ∈
      Set.range (fun i => Quotient.mk ambient (ArchiveAmbient.tiling models i)) :=
  geometric_of_upper (Nat.le_of_eq original_count) names models hp a sol asm u elig

#print axioms original_geometric
end Census.TrivialForest.P25Sparse
