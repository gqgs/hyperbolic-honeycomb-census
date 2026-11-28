import GeometricVertexFanKeys
import Mathlib.Data.List.Perm.Subperm

/-! Soundness of the coordinate link search's partial fan test on arbitrary
actual triangles. The chosen triangles may be in any order and either
order of the two neighbors other than the distinguished vertex. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Function
variable {X : Tiling} {o y : Point}

abbrev AtTip (X : Tiling) (o y : Point) := {u : AtSite X.val o // u.val.neighbor 0=y}
noncomputable def measured (f : AtTip X o y) := labelOf (flagType f.val.val)

noncomputable def orient (f : AtTip X o y) : OrientedAt X o y := by
  classical
  by_cases p : 0<signed f.val.val
  · exact ⟨f.val,f.property,p⟩
  · let g : AtSite X.val o := ⟨swapSides f.val.val,f.val.property⟩
    have tip : g.val.neighbor 0=y := by
      change f.val.val.neighbor ((Equiv.swap (1:Fin 3) 2) 0)=y
      simpa [Equiv.swap_apply_def,Fin.ext_iff] using f.property
    exact ⟨g,tip,by change 0<signed (swapSides _); rw [swap_sign]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt p) (signed_ne _))⟩

theorem orient_cell (f : AtTip X o y) : (orient f).val.val.cell=f.val.val.cell := by
  unfold orient; split <;> rfl

theorem orient_measured (r : OrientedAt X o y) (f : AtTip X o y) : shape r (orient f)=measured f := by
  rw [shape_metric]
  unfold orient; split
  · rfl
  · exact label_swap f.val.val

def capacity (b j : Fin 5) : Nat :=
  (![![1,2,2,0,0],![1,2,0,1,2],![0,0,4,2,0],![0,0,2,3,2],![0,0,0,4,4]] b) j

/-- The single selected fan must dominate all five observations at once. -/
def permitted (w : List (Fin 5)) : Bool :=
  (List.finRange 5).any fun b => (List.finRange 5).all fun j => decide (w.count j≤capacity b j)

theorem permitted_iff (w : List (Fin 5)) : permitted w=true ↔ ∃ b, ∀ j, w.count j≤capacity b j := by
  simp [permitted]

private theorem exact_capacity (w : List (Fin 5))
    (h : Wedge.pattern (w.count 0) (w.count 1) (w.count 2) (w.count 3) (w.count 4)=true) :
    ∃ b : Fin 5, ∀ j, w.count j=capacity b j := by
  simp [Wedge.pattern] at h
  rcases h with h|h|h|h|h
  · exact ⟨0,by intro j; fin_cases j <;> simp_all [capacity]⟩
  · exact ⟨1,by intro j; fin_cases j <;> simp_all [capacity]⟩
  · exact ⟨2,by intro j; fin_cases j <;> simp_all [capacity]⟩
  · exact ⟨3,by intro j; fin_cases j <;> simp_all [capacity]⟩
  · exact ⟨4,by intro j; fin_cases j <;> simp_all [capacity]⟩

theorem word_enum (ho : site X.val o) (r u : OrientedAt X o y) (n : Nat) :
    word ho r n u=(List.ofFn (fun i : Fin n => (orientedPerm ho)^[i.val] u)).map (shape r) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [word,List.ofFn_succ,List.map_cons,ih]; simp [Fin.val_succ,Function.iterate_succ_apply]

theorem oriented_partial (ho : site X.val o) (r : OrientedAt X o y) (p : List (OrientedAt X o y))
    (distinct : p.Nodup) : permitted (p.map (shape r))=true := by
  classical
  let n := minimalPeriod (orientedPerm ho) r
  let all := List.ofFn (fun i : Fin n => (orientedPerm ho)^[i.val] r)
  have sub : p.Subperm all := distinct.subperm (fun u _ => List.mem_ofFn.mpr (orbit_complete ho r u))
  obtain ⟨l,lr,ls⟩ := sub
  have select : (p.map (shape r)).Subperm (word ho r n r) := by
    rw [word_enum]
    exact ⟨l.map (shape r),lr.map (shape r),ls.map _⟩
  obtain ⟨b,fits⟩ := exact_capacity _ (physical_five ho r).2.2.2
  exact (permitted_iff _).mpr ⟨b,fun j => (List.subperm_iff_count.mp select j).trans_eq (fits j)⟩

/-- Every list of distinct actual triangles incident to the marked link
vertex passes the partial fan pruning rule. This quantifies over tilings
and reads the labels from the measured Gram data; it assumes no selected
link, completion, winding number, or supplied fan. -/
theorem partial_upper (p : List (AtTip X o y)) (distinct : (p.map (fun f => f.val.val.cell)).Nodup) :
    permitted (p.map measured)=true := by
  cases p with
  | nil => change permitted []=true; decide +kernel
  | cons a t =>
    let p := a::t
    let r := orient a
    have hp : (p.map orient).Nodup := by
      apply List.Nodup.of_map (fun u : OrientedAt X o y => u.val.val.cell)
      simpa only [List.map_map,Function.comp_def,orient_cell] using distinct
    have ho : site X.val o := ⟨a.val.val.cell,a.val.val.memberX,a.val.val.kind,
      Eq.mp (congrArg (corner a.val.val.kind a.val.val.cell) a.val.property) (Edge.flag_corner a.val.val)⟩
    have h := oriented_partial ho r (p.map orient) hp
    simpa only [List.map_map,Function.comp_def,orient_measured] using h

/-- A caller may supply independent integer side labels when it verifies
their three Gram products against each actual triangle. -/
theorem partial_labels (p : List (AtTip X o y)) (distinct : (p.map (fun f => f.val.val.cell)).Nodup)
    (readout : AtTip X o y → Fin 5)
    (checked : ∀ f∈p, keys (readout f)=keyOf (flagType f.val.val)) :
    permitted (p.map readout)=true := by
  have h : p.map readout=p.map measured := List.map_congr_left fun f hf =>
    keys_inj ((checked f hf).trans (key_label _).symm)
  rw [h]; exact partial_upper p distinct

#print axioms oriented_partial
#print axioms partial_upper
#print axioms partial_labels
end Census.Geometry.Recovery.SiteSphere.VertexFan
