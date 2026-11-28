import GeometricSharedCorners
/-! Rank three on the existing physical ordered flags of any eligible
tiling. The adjacent model is determined by the exposed facet; its one
remaining metric edge neighbor completes the ordering. -/
namespace Census.Geometry.Recovery.FacetRank
open Set Edge
variable {X Y : Tiling}

private theorem third {S : Type*} (e : Nonempty (Fin 3 ≃ S)) (a b : S) (ab : a≠b) :
    ∃! t : S, t≠a ∧ t≠b := by
  obtain ⟨f⟩ := e
  have small : ∀ i j : Fin 3, i≠j → ∃! k : Fin 3, k≠i ∧ k≠j := by unfold ExistsUnique; decide +kernel
  obtain ⟨k,ki,uniq⟩ := small (f.symm a) (f.symm b) (fun h => ab (f.symm.injective h))
  refine ⟨f k,⟨fun h => ki.1 ((f.eq_symm_apply).mpr h),fun h => ki.2 ((f.eq_symm_apply).mpr h)⟩,?_⟩
  rintro t ⟨ta,tb⟩
  exact (f.symm_apply_eq).mp (uniq _ ⟨fun h => ta (f.symm.injective h),fun h => tb (f.symm.injective h)⟩)

private theorem flag_ext {U : Family} {s t : Flag U} (cell : s.cell=t.cell) (root : s.x=t.x)
    (zero : s.neighbor 0=t.neighbor 0) (one : s.neighbor 1=t.neighbor 1) : s=t := by
  obtain ⟨g,copy,_,_⟩ := t.cornerFrame
  have sk : corner s.kind t.cell t.x := cell ▸ root ▸ flag_corner s
  have kind := ((intrinsicCorners copy s.kind t.x).mp sk).1
  let D := Neighbors t.kind t.cell t.x
  let a (i : Fin 3) : D := ⟨s.neighbor i,kind ▸ cell ▸ edge_corner s i,root ▸ s.edges i⟩
  let b (i : Fin 3) : D := ⟨t.neighbor i,edge_corner t i,t.edges i⟩
  have ai : Function.Injective a := fun _ _ h => s.separate (congrArg Subtype.val h)
  have bi : Function.Injective b := fun _ _ h => t.separate (congrArg Subtype.val h)
  have e0 : a 0 = b 0 := Subtype.ext zero
  have e1 : a 1 = b 1 := Subtype.ext one
  have sole := third (three (flag_corner t)) (b 0) (b 1) (fun h => (by decide : (0:Fin 3)≠1) (bi h))
  have match2 : a 2=b 2 := sole.unique
    ⟨fun e => (by decide : (2:Fin 3)≠0) (ai (e.trans e0.symm)),
     fun e => (by decide : (2:Fin 3)≠1) (ai (e.trans e1.symm))⟩
    ⟨fun e => (by decide : (2:Fin 3)≠0) (bi e),fun e => (by decide : (2:Fin 3)≠1) (bi e)⟩
  have ns : s.neighbor=t.neighbor := by
    funext i; fin_cases i
    · exact zero
    · exact one
    · exact congrArg Subtype.val match2
  cases s; cases t; congr

structure Across (f h : Flag X.val) : Prop where
  cell : h.cell = (Flag.incidence f).opposite.cell
  root : h.x = f.x
  first : h.neighbor 0 = f.neighbor 0
  second : h.neighbor 1 = f.neighbor 1

theorem make (f : Flag X.val) : ∃ h, Across f h := by
  let s := Flag.incidence f
  let B := s.opposite.cell
  obtain ⟨k,g,copy⟩ := X.property.models B s.opposite.member
  have sub : s.facet ⊆ f.cell := s.incident.2.2.1 ▸ inter_subset_left
  have selected : flagTriple f ⊆ s.facet := (selected_face f).2.1
  have own {x : Point} (c : corner f.kind f.cell x) (hx : x ∈ flagTriple f) :=
    across_corner c copy s.opposite.exposed sub (selected hx)
  have center := own (flag_corner f) (by simp [flagTriple,corners3])
  let D := Neighbors k B f.x
  let v : D := ⟨f.neighbor 0,own (edge_corner f 0) (by simp [flagTriple,corners3]),f.edges 0⟩
  let w : D := ⟨f.neighbor 1,own (edge_corner f 1) (by simp [flagTriple,corners3]),f.edges 1⟩
  have vw : v≠w := fun h => (by decide : (0:Fin 3)≠1) (f.separate (congrArg Subtype.val h))
  obtain ⟨t,sep,_⟩ := third (three center) v w vw
  let n : Fin 3 → D := Fin.cases v (Fin.cases w (fun _ => t))
  have inj : Function.Injective n := by
    intro i j eq; fin_cases i <;> fin_cases j
    · rfl
    · exact (vw eq).elim
    · exact (sep.1 eq.symm).elim
    · exact (vw eq.symm).elim
    · rfl
    · exact (sep.2 eq.symm).elim
    · exact (sep.1 eq).elim
    · exact (sep.2 eq).elim
    · rfl
  let h : Flag X.val := {
    cell := B, kind := k, x := f.x, neighbor := fun i => (n i).val
    memberX := s.opposite.member, separate := fun _ _ eq => inj (Subtype.ext eq)
    edges := fun i => (n i).property.2
    cornerFrame := ⟨g,copy,((intrinsicCorners copy k f.x).mp center).2,
      fun i => ((intrinsicCorners copy k _).mp (n i).property.1).2⟩ }
  exact ⟨h,⟨rfl,rfl,rfl,rfl⟩⟩

theorem Across.incidence {f h : Flag X.val} (p : Across f h) :
    Flag.incidence h = (Flag.incidence f).opposite := by
  refine FacetIncidence.ext p.cell ?_
  change flagFacet h=flagFacet f
  apply Eq.symm
  apply selected_unique
  · rw [p.cell]; exact (Flag.incidence f).opposite.exposed
  · have same : flagTriple h=flagTriple f := by unfold flagTriple; rw [p.root,p.first,p.second]
    rw [same]; exact (selected_face f).2.1

theorem Across.symm {f h : Flag X.val} (p : Across f h) : Across h f := by
  refine ⟨?_,p.root.symm,p.first.symm,p.second.symm⟩
  rw [p.incidence,FacetIncidence.involution]; rfl

theorem deterministic {f h j : Flag X.val} (a : Across f h) (b : Across f j) : h=j :=
  flag_ext (a.cell.trans b.cell.symm) (a.root.trans b.root.symm)
    (a.first.trans b.first.symm) (a.second.trans b.second.symm)

noncomputable def next (f : Flag X.val) : Flag X.val := (make f).choose
theorem step (f : Flag X.val) : Across f (next f) := (make f).choose_spec
theorem involution (f : Flag X.val) : next (next f)=f := deterministic (step _) (step f).symm

theorem equivariant (g : Motion) (m : maps g X.val Y.val) (f : Flag X.val) :
    next (mapsFlag g m f)=mapsFlag g m (next f) := by
  apply deterministic (step _)
  have move := step f
  refine ⟨?_,congrArg g.toEquiv move.root,congrArg g.toEquiv move.first,congrArg g.toEquiv move.second⟩
  change g.toEquiv '' (next f).cell=_
  rw [move.cell]
  exact FacetIncidence.congruent g m (s := Flag.incidence f) (t := Flag.incidence (mapsFlag g m f))
    rfl (selected_maps g m f)

private theorem maps_matches {f h : Flag X.val} {g : Motion} (m : maps g X.val X.val) (eq : Matches g f h) :
    mapsFlag g m f=h := flag_ext eq.2.1 eq.2.2.1 (eq.2.2.2 0) (eq.2.2.2 1)

theorem respects {f h : Flag X.val} (r : (flagOrbits X.val).r f h) : (flagOrbits X.val).r (next f) (next h) := by
  obtain ⟨g,m,eq⟩ := r
  have e := (equivariant g m f).symm.trans (congrArg next (maps_matches m eq))
  have hk := congrArg Flag.kind e
  have hc := congrArg Flag.cell e
  have hx := congrArg Flag.x e
  have hn (i : Fin 3) := congrArg (fun s : Flag X.val => s.neighbor i) e
  exact ⟨g,m,hk,hc,hx,hn⟩

noncomputable def rankThree (X : Tiling) : Equiv.Perm (Quotient (flagOrbits X.val)) where
  toFun := Quotient.map next (fun _ _ h => respects h)
  invFun := Quotient.map next (fun _ _ h => respects h)
  left_inv t := by induction t using Quotient.inductionOn with | _ f => exact congrArg _ (involution f)
  right_inv t := by induction t using Quotient.inductionOn with | _ f => exact congrArg _ (involution f)

#print axioms make
#print axioms involution
#print axioms equivariant
#print axioms rankThree
end Census.Geometry.Recovery.FacetRank
