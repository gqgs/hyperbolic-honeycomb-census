import RegisterStaticLibrary
import UniversalFaceMarking
import UniversalCellMarking
import RegisterMarkedFaces
import OppositeTables

/-! Rooted geometric charts for all four omitted ranks on every actual
selection from the 35 supplied problems. The opposite-cap problems are
excluded by their checked empty selectors. -/
namespace Census.RegisterMarks
open RegisterGauge EndpointRegister

private def firstTables : List Problem :=
  [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p1_0,p1_1,p1_2,p1_3,p1_4,p2_0,p2_1,p2_2,p2_3,p2_4,p2_5]

private def opposite : List Problem :=
  [p3_0,p3_1,p3_2,p3_3,p3_4,p3_5,p3_6,p3_7,p3_8,p3_9,p3_10,p3_11,p3_12,p3_13,p3_14,p3_15]

theorem contributing_of_solution {p : Problem} (hp : p ∈ suppliedTables) {ids : List Nat}
    (good : ids ∈ fullSolutions p) : p ∈ Static.constructiveTables := by
  have pieces : suppliedTables = (firstTables ++ opposite) ++ [p4_0,p5_0] := rfl
  have other : Static.constructiveTables = firstTables ++ [p4_0,p5_0] := rfl
  rw [pieces,List.mem_append,List.mem_append] at hp
  rw [other,List.mem_append]
  rcases hp with (h|h)|h
  · exact Or.inl h
  · have zero := List.mem_map_of_mem (f := fun t : Problem => (fullSolutions t).length) h
    rw [show opposite.map (fun t => (fullSolutions t).length) = List.replicate 16 0 from
      OppositeBalance.all_opposite_empty] at zero
    have z : (fullSolutions p).length = 0 := (List.mem_replicate.mp zero).2
    have empty := List.length_eq_zero_iff.mp z
    exact False.elim (List.not_mem_nil (empty ▸ good))
  · exact Or.inr h

noncomputable def universalMark {p : Problem} (hp : p ∈ suppliedTables)
    (hc : p ∈ Static.constructiveTables) {e : Nat} (a : Accepted p e) (q : Fin p.n) :
    (k : Fin 4) → Located a library k q
  | ⟨0,_⟩ => (Static.vertex_and_edge hc a q).some.1
  | ⟨1,_⟩ => (Static.vertex_and_edge hc a q).some.2
  | ⟨2,_⟩ => UniversalFace.marking hp a q
  | ⟨3,_⟩ => UniversalCell.marking hp a q
  | ⟨n+4,hn⟩ => False.elim (by omega)

/-- A single physical certificate for each of the seventeen template graphs
suffices on every original supplied selection, with arbitrary base state. -/
theorem flags_of_physical_templates (physical : ∀ t, GeometryOf (library t)) {p : Problem}
    (hp : p ∈ suppliedTables) {ids : List Nat} (good : ids ∈ fullSolutions p) :
    ∃ e, assembled p ids = some e ∧ ∃ a : Accepted p e, ∀ q : Fin p.n,
      Develops hp a q ∧ FaceToFace hp a q := by
  obtain ⟨e,he,a⟩ := of_valid hp (List.mem_filter.mp good).2
  refine ⟨e,he,a,?_⟩
  intro q
  have d : Develops hp a q := develops_of_located physical
    (fun k s => universalMark hp (contributing_of_solution hp good) a s k)
  exact ⟨d,d.faceToFace⟩

#print axioms contributing_of_solution
#print axioms universalMark
#print axioms flags_of_physical_templates
end Census.RegisterMarks
