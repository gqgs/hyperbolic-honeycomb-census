import GeometricFacetThird
import GeometricVertexFanSectors

/-! A signed gallery step at a physical link vertex. The change of
determinant is deduced from the opposite closed halfspaces and the
nonsingular direction bases of the two cells. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Set Orientation
variable {X : Tiling} {o : Point}

noncomputable def signed {Y : Family} (f : Geometry.Flag Y) :=
  triple (xyz3 f 0) (xyz3 f 1) (xyz3 f 2)

theorem signed_ne {Y : Family} (f : Geometry.Flag Y) : signed f≠0 := by
  have h := third_det f
  change |signed f|=_ at h
  intro z
  rw [z,abs_zero] at h
  cases k : f.kind <;> rw [k] at h <;> norm_num [detSize] at h

theorem across_sign (f : Geometry.Flag X.val) : signed f*signed (FacetRank.next f)<0 := by
  let h := FacetRank.next f
  have step := FacetRank.step f
  have start (i : Fin 3) (eq : h.neighbor i=f.neighbor i) : xyz3 h i=xyz3 f i := by
    change direction h.x (h.neighbor i)=direction f.x (f.neighbor i)
    rw [step.root,eq]
  have A := start 0 step.first
  have B := start 1 step.second
  obtain ⟨_,proper,n,b,upper,cut⟩ := (selected_face f).1
  let L := planeFunctional f.x n
  have support (y) (mem : y∈flagTriple f) : n.dot y.val=b :=
    ((Set.ext_iff.mp cut y).mp ((selected_face f).2.1 mem)).2
  have center := support f.x (by simp [flagTriple,corners3])
  have nz : ∃ z,L z≠0 := by
    obtain ⟨y,_,off⟩ : ∃ y∈f.cell,n.dot y.val≠b := by
      by_contra! bad
      apply proper
      exact cut.trans (Set.Subset.antisymm (fun _ hi => hi.1) (fun y hy => ⟨hy,bad y hy⟩))
    exact ⟨direction f.x y,by change planeFunctional _ _ _≠0; rw [eval_plane,center]; exact mul_ne_zero (plane_factor _).ne' (sub_ne_zero.mpr off)⟩
  have zero (i : Fin 3) (hi : f.neighbor i∈flagTriple f) : L (xyz3 f i)=0 := by
    change planeFunctional f.x n (direction f.x (f.neighbor i))=0
    rw [eval_plane,support _ hi,center,sub_self,mul_zero]
  have z0 := zero 0 (by simp [flagTriple,corners3])
  have z1 := zero 1 (by simp [flagTriple,corners3])
  have nonzero (g : Geometry.Flag X.val) (u : L (xyz3 g 0)=0) (v : L (xyz3 g 1)=0) :
      L (xyz3 g 2)≠0 := by
    intro w
    obtain ⟨z,no⟩ := nz
    exact no (functional_spans g L (by intro i; fin_cases i <;> assumption) z)
  have neg : L (xyz3 f 2)<0 := by
    apply lt_of_le_of_ne _ (nonzero _ z0 z1)
    change planeFunctional f.x n (direction f.x (f.neighbor 2))≤0
    rw [eval_plane,center]
    exact mul_nonpos_of_nonneg_of_nonpos (plane_factor _).le (sub_nonpos.mpr (upper _ (corner_peak (Edge.edge_corner f 2)).1))
  have pos : 0<L (xyz3 h 2) := by
    apply lt_of_le_of_ne _ (nonzero _ (A.symm ▸ z0) (B.symm ▸ z1)).symm
    change 0≤planeFunctional f.x n (direction h.x (h.neighbor 2))
    rw [step.root,eval_plane,center]
    exact mul_nonneg (plane_factor _).le (sub_nonneg.mpr ((Flag.incidence f).far_side upper cut _ (step.cell ▸ (corner_peak (Edge.edge_corner h 2)).1)))
  have cramer (a b c d : Triple) : triple a b c • d=triple d b c • a+triple a d c • b+triple a b d • c := by
    ext <;> simp [triple,cross,dot] <;> ring
  have cr := congrArg L (cramer (xyz3 f 0) (xyz3 f 1) (xyz3 f 2) (xyz3 h 2))
  simp only [map_add,map_smul,z0,z1,smul_eq_mul,mul_zero,zero_add] at cr
  have law : signed f*L (xyz3 h 2)=signed h*L (xyz3 f 2) := by
    unfold signed; rw [A,B]; exact cr
  rcases lt_or_gt_of_ne (signed_ne f) with hf|hf
  · apply mul_neg_of_neg_of_pos hf
    exact pos_of_mul_neg_left (law ▸ mul_neg_of_neg_of_pos hf pos) neg.le
  · apply mul_neg_of_pos_of_neg hf
    exact neg_of_mul_pos_left (law ▸ mul_pos hf pos) neg.le

noncomputable def swapSides {Y : Family} (f : Geometry.Flag Y) := reorder (Equiv.swap (1:Fin 3) 2) f

theorem swap_sign {Y : Family} (f : Geometry.Flag Y) : signed (swapSides f)= -signed f := by
  have cols (i : Fin 3) : xyz3 (swapSides f) i=xyz3 f (Equiv.swap (1:Fin 3) 2 i) := rfl
  simp only [signed,cols]
  norm_num [Equiv.swap_apply_def,Fin.ext_iff]
  simp [triple,cross,dot]; ring

noncomputable def successor (f : Geometry.Flag X.val) := FacetRank.next (swapSides f)
theorem successor_pos (f : Geometry.Flag X.val) (positive : 0<signed f) : 0<signed (successor f) := by
  have h := across_sign (X:=X) (swapSides f)
  rw [swap_sign,neg_mul,neg_lt_zero] at h
  exact pos_of_mul_pos_right h positive.le

/-- The outgoing ray of a wedge is the incoming ray of its genuine next
wedge; no angular matching rule is stipulated. -/
theorem successor_boundary (f : Geometry.Flag X.val) :
    (successor f).x=f.x ∧ (successor f).neighbor 0=f.neighbor 0 ∧
    (successor f).neighbor 1=f.neighbor 2 := by
  have s := FacetRank.step (X:=X) (swapSides f)
  refine ⟨s.root, s.first.trans ?_,s.second.trans ?_⟩
  · change f.neighbor ((Equiv.swap (1:Fin 3) 2) 0)=f.neighbor 0
    norm_num [Equiv.swap_apply_def,Fin.ext_iff]
  · change f.neighbor ((Equiv.swap (1:Fin 3) 2) 1)=f.neighbor 2
    simp

#print axioms across_sign
#print axioms successor_pos
end Census.Geometry.Recovery.SiteSphere.VertexFan
