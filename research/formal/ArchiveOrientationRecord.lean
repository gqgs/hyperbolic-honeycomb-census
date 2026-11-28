import ArchivePreservingCensus
import ArchiveNamedMarkings

namespace Census.ArchiveOrientation
open EndpointRegister TrivialMask ArchiveNamedMarkings

theorem record_table {row : Nat × Nat} {p : Problem} (table : tableFor row.1=some p) :
    preservingRecord row ↔ RealPreserving p row.2 := by
  obtain ⟨tag,m⟩ := row
  change tableFor tag=some p at table
  unfold tableFor at table
  split at table <;> simp_all [preservingRecord]

theorem record_realization {row : Nat × Nat} {p : Problem} (table : tableFor row.1=some p)
    (hp : p∈suppliedTables) {ids : List Nat} (good : ids∈fullSolutions p)
    (bits : mask ids=row.2) (q : Fin p.n) : preservingRecord row ↔ Preserves hp good q := by
  rw [record_table table,←bits]
  exact every_realization hp good q

#print axioms record_realization
end Census.ArchiveOrientation
