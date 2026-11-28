import GeometricMachineNames

/-! The integer labels are shortest-path distances from the first row of
each prototype. Only the strict descent property and the zero row are
used by the proof. The finite checks replay those properties on all rows. -/
namespace Census.Geometry.Recovery.Machine
open Set

private def heights : Kind → Array Nat
  | .tetra => #[0,1,1,2,2,3,1,2,2,3,3,4,2,3,3,4,4,5,3,4,4,5,5,6]
  | .truncatedTetra => #[0,1,1,2,2,3,1,2,2,3,3,4,2,3,3,4,4,5,3,4,4,5,5,6,6,5,7,8,6,7,7,6,8,9,7,8,4,5,5,6,6,7,7,8,6,7,9,8,8,7,9,10,8,9,5,6,6,7,7,8,8,9,7,8,10,9,9,10,8,9,11,10]
  | .truncatedOcta => #[0,1,1,2,2,3,1,2,2,3,3,4,2,3,3,4,4,5,3,4,4,5,5,6,3,4,4,5,5,6,4,5,5,6,6,7,5,6,6,7,7,8,6,7,7,8,8,9,5,6,6,7,7,8,6,7,7,8,8,9,6,7,7,8,8,9,7,8,8,9,9,10,7,8,8,9,9,10,8,9,9,10,10,11,8,9,9,10,10,11,9,10,10,11,11,12,8,9,9,10,10,11,9,10,10,11,11,12,10,11,11,12,12,13,11,12,12,13,13,14,11,12,12,13,13,14,12,13,13,14,14,15,13,14,14,15,15,16,14,15,15,16,16,17]
private def height (k : Kind) (w : Row) := (heights k)[(rows k).idxOf w]?.getD 99
private def anchor (k : Kind) := (rows k).head!

private theorem graph (k : Kind) : (rows k).all (fun w => decide (
    w=anchor k ∨ ∃ r : Fin 3, height k (inner k r w) < height k w)) = true := by cases k <;> decide +kernel

noncomputable def inside {X : Family} (r : Fin 3) (f : Flag X) : Flag X :=
  Fin.cases (Edge.next f) (Fin.cases (reorder (Equiv.swap 0 1) f) (fun _ => reorder (Equiv.swap 1 2) f)) r

theorem Names.inside {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w) (r : Fin 3) :
    Names k g (Machine.inside r f) (inner k r w) := by
  fin_cases r
  · exact h.zero
  · exact h.one
  · exact h.two

abbrev CellWalk {X : Family} (f h : Flag X) :=
  Relation.EqvGen (fun u v : Flag X => ∃ r : Fin 3, inside r u=v) f h

private theorem reduces {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w) :
    ∃ j, CellWalk f j ∧ Names k g j (anchor k) := by
  match (of_decide_eq_true (List.all_eq_true.mp (graph k) w (mem_rows.mpr h.good))) with
  | Or.inl eq => exact ⟨f,.refl _,eq ▸ h⟩
  | Or.inr ⟨r,smaller⟩ =>
    obtain ⟨t,path,atRoot⟩ := reduces (h.inside r)
    exact ⟨t,.trans _ _ _ (.rel _ _ ⟨r,rfl⟩) path,atRoot⟩
termination_by height k w

theorem same_cell_connected {X : Family} {f h : Flag X} (cell : f.cell=h.cell) : CellWalk f h := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  have rep : modelCopy h.cell f.kind g := cell ▸ copy
  have kind := ((intrinsicCorners rep h.kind h.x).mp (Edge.flag_corner h)).1
  obtain ⟨_,rawF⟩ := has_name rfl copy (f:=f)
  obtain ⟨_,rawH⟩ := has_name kind rep (f:=h)
  obtain ⟨a,pathA,sa⟩ := reduces rawF
  obtain ⟨b,pathB,sb⟩ := reduces rawH
  obtain rfl := sa.unique_flag sb
  exact .trans _ _ _ pathA (.symm _ _ pathB)

#print axioms same_cell_connected
end Census.Geometry.Recovery.Machine
