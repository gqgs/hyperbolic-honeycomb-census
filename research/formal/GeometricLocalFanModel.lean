import GeometricLocalFanStock
import GeometricLocalFanGroups
import Mathlib.Data.List.Count

namespace Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
open Machine Set Census.LocalFanTrace
variable {d : Data} {nFaces : Nat} {point : Nat→Triple} {F : Triple→Triple} {X : Tiling} {o : Point}

theorem fan (D : Dictionary d nFaces point) (injF : Function.Injective F)
    (orth : ∀ a b,dot (F a) (F b)=dot a b) {present : Nat→Prop}
    (valid : ∀ i, present i → i<nFaces ∧ Hit d point F X o i)
    (v : Nat) (xs : List Nat) (nd : xs.Nodup) (h : ∀ i∈xs,present i) : fits d v xs=true := by
  classical
  let ys := xs.filter (fun i => touches (d.face i) v)
  let raw (i : Nat) := tag (d.face i) (slot (d.face i) v)
  have count (j : Nat) : (ys.map raw).count j=(group d v j xs).length :=
    raw_counts d v j xs (fun i hi => D.separate i (valid i (h i hi)).1)
  by_cases empty : ys=[]
  · apply fits_of_bound 0
    intro j
    rw [←count,empty]; simp
  let I := Fin ys.length
  let row (i : I) := ys.get i
  have hits (i : I) : row i∈xs ∧ touches (d.face (row i)) v=true := List.mem_filter.mp (ys.get_mem i)
  have data (i : I) := valid (row i) (h _ (hits i).1)
  let f (i : I) := (data i).2.choose
  have placed (i : I) := (data i).2.choose_spec
  let s (i : I) := slot (d.face (row i)) v
  let g (i : I) := turnFlag (f i) (s i)
  let b : I := ⟨0,List.length_pos_iff.mpr empty⟩
  have first (i : I) : F (xyz3 (g i).val 0)=point v := by
    change F (xyz3 (f i).val ((Equiv.swap 0 (s i)) 0))=point v
    rw [Equiv.swap_apply_left,placed]
    exact congrArg point (tip_slot _ _ (hits i).2)
  let y := (g b).val.neighbor 0
  have shell (u : AtSite X.val o) : coshSq o (u.val.neighbor 0)=64 := by simpa only [u.property] using u.val.edges 0
  have loc (i : I) : (g i).val.neighbor 0=y := by
    apply direction_injective o (shell _) (shell _)
    have eq := injF ((first i).trans (first b).symm)
    change direction (g i).val.x ((g i).val.neighbor 0)=direction (g b).val.x ((g b).val.neighbor 0) at eq
    simpa only [(g i).property,(g b).property] using eq
  let named (i : I) : AtTip X o y := ⟨g i,loc i⟩
  have inject : Function.Injective (fun i : I => (named i).val.val.cell) := by
    intro i j eq
    have owners : (f i).val.cell=(f j).val.cell := eq
    have ids := common_node D (data i).1 (data j).1 (f i) (f j) (placed i) (placed j) (node_eq_of_cell owners)
    exact (List.nodup_iff_injective_get.mp (List.Nodup.filter _ nd)) ids
  let names := List.ofFn named
  have separate : (names.map fun u => u.val.val.cell).Nodup := by
    rw [show names=List.ofFn named from rfl,List.map_ofFn]
    exact List.nodup_ofFn_ofInjective inject
  have labels (i : I) : (measured (named i)).val=raw (row i) :=
    (read_tag D orth (data i).1 (f i) (placed i) (s i)).symm
  have eq : ((names.map measured).map Fin.val)=ys.map raw := by
    calc ((names.map measured).map Fin.val)=List.ofFn (fun i : I => (measured (named i)).val) := by
           simp only [names,List.map_ofFn,Function.comp_def]; rfl
         _=List.ofFn (fun i : I => raw (ys.get i)) := congrArg List.ofFn (funext labels)
         _=ys.map raw := (List.map_ofFn ys.get raw).symm.trans (congrArg (List.map raw) (List.ofFn_get ys))
  obtain ⟨b,bound⟩ := (permitted_iff _).mp (partial_upper names separate)
  apply fits_of_bound b
  intro j
  rw [←count,←eq,List.count_map_of_injective _ _ Fin.val_injective j]
  exact bound j

theorem model (D : Dictionary d nFaces point) (injF : Function.Injective F)
    (orth : ∀ a b,dot (F a) (F b)=dot a b) {present : Nat→Prop}
    (valid : ∀ i, present i → i<nFaces ∧ Hit d point F X o i)
    (across : ∀ i, i<d.wallCount → present (d.wall i).source → ∃ j∈(d.wall i).options, present j) :
    Model d present := ⟨across,stock D orth valid,fan D injF orth valid⟩

#print axioms fan
#print axioms model
end Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
