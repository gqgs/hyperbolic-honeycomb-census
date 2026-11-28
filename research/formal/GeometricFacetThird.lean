import GeometricRoundEdgeCount

namespace Census.Geometry.Recovery.SiteSphere
open Machine Set Orientation

theorem functional_spans {F : Family} (f : Geometry.Flag F) (L : Triple →ₗ[ℝ] ℝ)
    (zero : ∀ i, L (xyz3 f i)=0) (v : Triple) : L v=0 := by
  let T := roundEquiv f.x
  let m := L.comp T.toLinearEquiv.toLinearMap
  have kills (i : Fin 3) : m (edgeBasis f i)=0 := by
    have h := zero i
    change L ((3:ℝ) • T ((edgePoint f i).val))=0 at h
    rw [map_smul,smul_eq_mul] at h
    rw [edgeBasis_apply]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have killed (z : Triple) : m z=0 := by
    rw [← (edgeBasis f).sum_repr z,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,kills,smul_zero]
  exact (show L v = m (T.symm v) by change L v=L (T (T.symm v)); rw [T.apply_symm_apply]).trans (killed _)

private theorem unique_tip {F H : Family} (f : Geometry.Flag F) (h : Geometry.Flag H)
    (kind : f.kind=h.kind) (shape : flagType f=flagType h)
    (sameA : xyz3 f 0=xyz3 h 0) (sameB : xyz3 f 1=xyz3 h 1)
    (L : Triple →ₗ[ℝ] ℝ) (nz : ∃ z,L z≠0) (za : L (xyz3 f 0)=0) (zb : L (xyz3 f 1)=0)
    (pos : 0≤L (xyz3 f 2)) (other : 0≤L (xyz3 h 2)) : xyz3 f 2=xyz3 h 2 := by
  have strict : 0<L (xyz3 f 2) := by
    apply lt_of_le_of_ne pos
    intro eq
    obtain ⟨z,notzero⟩ := nz
    apply notzero
    exact functional_spans f L (by intro i; fin_cases i <;> first | exact za | exact zb | exact eq.symm) z
  obtain ⟨s,hs,fs⟩ := third_vertex f
  obtain ⟨r,hr,hrule⟩ := third_vertex h
  rw [←kind] at hr
  rw [←shape,←sameA,←sameB] at hrule
  by_cases eq : s=r
  · rw [fs,hrule,eq]
  · have neg : s = -r := by rcases hs with hs|hs <;> rcases hr with hr|hr <;> omega
    rw [fs] at strict
    rw [hrule] at other
    simp only [map_smul,map_add,za,zb,smul_eq_mul,mul_zero,zero_add,neg,Int.cast_neg] at strict other
    linarith

noncomputable def planeFunctional (o : Point) (n : V) : Triple →ₗ[ℝ] ℝ :=
  (dotMap n).comp (roundEquiv o).symm.toLinearEquiv.toLinearMap

theorem eval_plane (o y : Point) (n : V) :
    planeFunctional o n (direction o y) =
      (3*(radius y*Real.sqrt 63)⁻¹)*(n.dot y.val-n.dot o.val) := by
  change dotMap n ((roundEquiv o).symm ((3:ℝ) • roundEquiv o (edgeDir o y)))=_
  simp only [map_smul,ContinuousLinearEquiv.symm_apply_apply,edgeDir,map_sub,smul_eq_mul]
  change 3*((radius y*Real.sqrt 63)⁻¹*(n.dot y.val-n.dot o.val))=_
  ring

theorem plane_factor (y : Point) : 0<3*(radius y*Real.sqrt 63)⁻¹ :=
  mul_pos (by norm_num) (inv_pos.mpr (mul_pos (radius_pos _) (by positivity)))

/-- Across a common placed flag face, the metric tag determines the third
edge endpoint of the neighboring cell. Both possible tilings fill the far
side of the same facet. -/
theorem opposite_third {X Y : Tiling} (f : Geometry.Flag X.val) (h : Geometry.Flag Y.val)
    (cell : f.cell=h.cell) (root : f.x=h.x)
    (zero : f.neighbor 0=h.neighbor 0) (one : f.neighbor 1=h.neighbor 1)
    (kind : (FacetRank.next f).kind=(FacetRank.next h).kind)
    (tag : flagType (FacetRank.next f)=flagType (FacetRank.next h)) :
    (FacetRank.next f).neighbor 2=(FacetRank.next h).neighbor 2 := by
  let F := FacetRank.next f
  let H := FacetRank.next h
  have ff := FacetRank.step f
  have hh := FacetRank.step h
  have facet : flagFacet f=flagFacet h := by simp only [flagFacet,flagTriple,cell,root,zero,one]
  obtain ⟨_,proper,n,b,upper,cut⟩ := (selected_face f).1
  have upper' (y) (hy : y∈h.cell) : n.dot y.val≤b := upper _ (cell.symm ▸ hy)
  have cut' : flagFacet h={x | x∈h.cell ∧ n.dot x.val=b} := facet.symm.trans (cut.trans (by rw [cell]))
  have support (y) (mem : y∈flagTriple f) : n.dot y.val=b :=
    ((Set.ext_iff.mp cut y).mp ((selected_face f).2.1 mem)).2
  have center := support f.x (by simp [flagTriple,corners3])
  let L := planeFunctional f.x n
  have nz : ∃ z,L z≠0 := by
    obtain ⟨y,_,off⟩ : ∃ y∈f.cell,n.dot y.val≠b := by
      by_contra! bad
      apply proper
      exact cut.trans (Set.Subset.antisymm (fun _ hi => hi.1) (fun y hy => ⟨hy,bad y hy⟩))
    exact ⟨direction f.x y,by change planeFunctional _ _ _≠0; rw [eval_plane,center]; exact mul_ne_zero (plane_factor _).ne' (sub_ne_zero.mpr off)⟩
  have equal (i : Fin 3) (pair : F.neighbor i=H.neighbor i) : xyz3 F i=xyz3 H i := by
    change direction F.x (F.neighbor i)=direction H.x (H.neighbor i)
    rw [pair,ff.root,hh.root,root]
  have start (i : Fin 3) (eq : F.neighbor i=f.neighbor i) (inc : f.neighbor i∈flagTriple f) :
      L (xyz3 F i)=0 := by
    change planeFunctional f.x n (direction F.x (F.neighbor i))=0
    rw [ff.root,eq,eval_plane,support _ inc,center,sub_self,mul_zero]
  have side (o y : Point) (eq : o=f.x) (pos : b≤n.dot y.val) : 0≤L (direction o y) := by
    subst o
    rw [show L=planeFunctional f.x n from rfl,eval_plane,center]
    exact mul_nonneg (plane_factor _).le (sub_nonneg.mpr pos)
  have fmem : F.neighbor 2 ∈ (Flag.incidence f).opposite.cell := by
    rw [←ff.cell]; exact (corner_peak (Edge.edge_corner F 2)).1
  have hmem : H.neighbor 2 ∈ (Flag.incidence h).opposite.cell := by
    rw [←hh.cell]; exact (corner_peak (Edge.edge_corner H 2)).1
  have points := unique_tip F H kind tag (equal 0 (ff.first.trans (zero.trans hh.first.symm)))
    (equal 1 (ff.second.trans (one.trans hh.second.symm))) L nz
    (start _ ff.first (by simp [flagTriple,corners3])) (start _ ff.second (by simp [flagTriple,corners3]))
    (side _ _ ff.root ((Flag.incidence f).far_side upper cut _ fmem))
    (side _ _ (hh.root.trans root.symm) ((Flag.incidence h).far_side upper' cut' _ hmem))
  apply direction_injective f.x
  · change coshSq f.x (F.neighbor 2)=64; rw [←ff.root]; exact F.edges 2
  · change coshSq f.x (H.neighbor 2)=64; rw [root,←hh.root]; exact H.edges 2
  · change direction F.x (F.neighbor 2)=direction H.x (H.neighbor 2) at points
    rwa [ff.root,hh.root,←root] at points

#print axioms opposite_third
end Census.Geometry.Recovery.SiteSphere
