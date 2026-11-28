import GeometricVertexFanMarking

namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Set Orientation
variable {X : Tiling} {o y : Point}
abbrev Mark := OrientedAt X o y

noncomputable def column (u : Mark (X:=X) (o:=o) (y:=y)) := xyz3 u.val.val
noncomputable def spaceBasis (u : Mark (X:=X) (o:=o) (y:=y)) := edgeBasis u.val.val
noncomputable def screen (r : Mark (X:=X) (o:=o) (y:=y)) : Triple →ₗ[ℝ] P2 :=
  (chart (column r 0) (column r 1)).comp ((3:ℝ) • roundMap o)
noncomputable def ray (r u : Mark (X:=X) (o:=o) (y:=y)) (k : Fin 3) := screen r (spaceBasis u k)

theorem common_tip (r u : Mark (X:=X) (o:=o) (y:=y)) : column u 0=column r 0 := by
  change direction u.val.val.x (u.val.val.neighbor 0)=direction r.val.val.x (r.val.val.neighbor 0)
  rw [u.val.property,r.val.property,u.property.1,r.property.1]

theorem ray_column (r u : Mark (X:=X) (o:=o) (y:=y)) (i : Fin 3) :
    ray r u i=chart (column r 0) (column r 1) (column u i) := by
  change chart _ _ ((3:ℝ) • roundMap o (edgeBasis u.val.val i))=chart _ _ ((3:ℝ) • roundMap u.val.val.x (edgePoint u.val.val i).val)
  rw [edgeBasis_apply]; congr 1
  exact congrArg (fun t : Point => (3:ℝ) • roundMap t (edgePoint u.val.val i).val) u.val.property.symm

theorem referenceD (r : Mark (X:=X) (o:=o) (y:=y)) : 0<81-dot (column r 0) (column r 1)^2 := by
  rw [column,xyz_dot]
  have test : ∀ i : Fin 7, 0<81-(gval i 0 1)^2 := by decide +kernel
  exact_mod_cast test (flagType r.val.val)

theorem ray_zero (r u : Mark (X:=X) (o:=o) (y:=y)) : ray r u 0=0 := by
  rw [ray_column,common_tip r u]; exact chart_axis _ _ (xyz_norm _ _)

theorem ray_start (r : Mark (X:=X) (o:=o) (y:=y)) :
    ray r r 1=(81-dot (column r 0) (column r 1)^2,0) := by
  rw [ray_column]; exact chart_start _ _ (xyz_norm _ _)

theorem ray_increasing (r u : Mark (X:=X) (o:=o) (y:=y)) : 0<det2 (ray r u 1) (ray r u 2) := by
  rw [ray_column,ray_column]
  have h := (chart_forms (column r 0) (column r 1) (column u 1) (column u 2) (xyz_norm _ _) (xyz_norm _ _)).2
  rw [h]
  apply mul_pos (referenceD r)
  rw [←common_tip r u]
  exact mul_pos (by norm_num) u.property.2

theorem native_step (r u : Mark (X:=X) (o:=o) (y:=y)) :
    ∃ j : Fin 5, ∃ m : ℝ, 0<m ∧ dot2 (ray r u 1) (ray r u 2)=m*wedgeRe j ∧
      det2 (ray r u 1) (ray r u 2)=m*wedgeIm j := by
  have d := referenceD r
  rw [←common_tip r u] at d
  obtain ⟨j,m,p,real,imag⟩ := chart_native u.val.val (column r 1) (xyz_norm _ _) d
  rw [←abs_of_pos (ray_increasing r u),ray_column,ray_column,←common_tip r u]
  exact ⟨j,m,p,real,imag⟩

theorem grid_in_sector (r u : Mark (X:=X) (o:=o) (y:=y)) :
    ∃ i : Fin 10, 0<det2 (ray r u 1) (grid i) ∧ 0<det2 (grid i) (ray r u 2) := by
  obtain ⟨j,m,mp,re,im⟩ := native_step r u
  apply grid_hits
  · rw [re]; exact mul_pos mp (by exact_mod_cast (show ∀ j : Fin 5, 0<wedgeRe j by decide +kernel) j)
  · rw [re,im]
    have h : (3:ℝ)*wedgeRe j≤4*wedgeIm j := by exact_mod_cast (show ∀ i : Fin 5, 3*wedgeRe i≤4*wedgeIm i by decide +kernel) j
    linarith only [mul_le_mul_of_nonneg_left h mp.le]

theorem screen_coords (r u : Mark (X:=X) (o:=o) (y:=y)) (v : Triple) :
    screen r v = (spaceBasis u).coord 1 v • ray r u 1 + (spaceBasis u).coord 2 v • ray r u 2 := by
  conv_lhs => rw [←(spaceBasis u).sum_repr v,map_sum,Fin.sum_univ_three]
  simp only [map_smul]
  rw [show screen r (spaceBasis u 0)=0 from ray_zero r u,smul_zero,zero_add]; rfl

theorem openFlag_det (r u : Mark (X:=X) (o:=o) (y:=y)) (v : Triple) :
    v∈openFlag u.val ↔ 0<det2 (ray r u 1) (screen r v) ∧ 0<det2 (screen r v) (ray r u 2) := by
  let U := ray r u 1; let V := ray r u 2
  have h1 (x z : ℝ) : det2 U (x • U+z • V)=z*det2 U V := by simp [det2]; ring
  have h2 (x z : ℝ) : det2 (x • U+z • V) V=x*det2 U V := by simp [det2]; ring
  rw [screen_coords r u v,h1,h2]
  rw [mul_pos_iff_of_pos_right (ray_increasing r u),mul_pos_iff_of_pos_right (ray_increasing r u)]
  constructor
  · exact fun h => ⟨h 2 (by decide),h 1 (by decide)⟩
  · intro h k ne; fin_cases k <;> first | exact (ne rfl).elim | exact h.2 | exact h.1

theorem screen_onto (r : Mark (X:=X) (o:=o) (y:=y)) : Function.Surjective (screen r) := by
  intro w
  let u := ray r r 1; let v := ray r r 2
  let D := det2 u v
  have nz : D≠0 := (ray_increasing r r).ne'
  refine ⟨(det2 w v/D) • spaceBasis r 1 + (det2 u w/D) • spaceBasis r 2,?_⟩
  rw [map_add,map_smul,map_smul]
  change (det2 w v/D) • u+(det2 u w/D) • v=w
  ext <;> dsimp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp [nz] <;> simp [D,det2] <;> ring

#print axioms native_step
#print axioms openFlag_det
end Census.Geometry.Recovery.SiteSphere.VertexFan
