import ArchivePositive
import UniversalInventoryRealization

namespace Census.ArchivePositiveGeometry
open Geometry RegisterGauge RegisterMarks EndpointRegister UniversalSite TrivialMask

/-- Every listed mask has a selector and a corresponding developed coarse
family. The certificate keeps the original table, mask and base states. -/
def Realized (p : Problem) (m : Nat) : Prop :=
  ∃ (hp : p ∈ suppliedTables) (ids : List Nat), ids ∈ fullSolutions p ∧ mask ids = m ∧
    ∃ e, assembled p ids = some e ∧ ∃ a : Accepted p e,
      (∃ root : Fin p.n, Eligible (family hp a root)) ∧
      ∀ q : Fin p.n, Develops hp a q ∧ FaceToFace hp a q ∧ Eligible (family hp a q)

private theorem supplied_nonempty : suppliedTables.all (fun t => decide (0 < t.n)) = true :=
  by decide +kernel

theorem of_membership {p : Problem} {m : Nat} (hp : p ∈ suppliedTables)
    (mark : m ∈ rawMasks p) : Realized p m := by
  obtain ⟨ids,ok,eq⟩ := List.mem_map.mp mark
  obtain ⟨e,he,a,h⟩ := eligible_of_solution hp ok
  let root : Fin p.n := ⟨0,of_decide_eq_true (List.all_eq_true.mp supplied_nonempty p hp)⟩
  exact ⟨hp,ids,ok,eq,e,he,a,⟨root,(h root).2.2⟩,h⟩

#print axioms of_membership
end Census.ArchivePositiveGeometry
