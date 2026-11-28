import GeometricSiteConnectivity

/-! A Klein metric motion takes a finite halfspace hull into the
ordinary coordinate convex hull of the transported points. -/
namespace Census.Geometry.Recovery.Machine
open Set Projective

private def coeff (f : Triple →ₗ[ℝ] ℝ) : V := ⟨f (1,0,0),f (0,1,0),f (0,0,1)⟩
private theorem evaluates (f : Triple →ₗ[ℝ] ℝ) (p : Point) : f (flat p)=(coeff f).dot p.val := by
  have eq : flat p = p.val.x • (1,0,0) + p.val.y • (0,1,0) + p.val.z • (0,0,1) := by
    ext <;> simp [flat,xyz]
  rw [eq,map_add,map_add,map_smul,map_smul,map_smul]
  simp [coeff,V.dot,mul_comm]

private def normal4 (n : V) (b : ℝ) : R4 := four n.x n.y n.z (-b)
private theorem evaluates4 (n : V) (b : ℝ) (p : Point) :
    linear (normal4 n b) (hom p.val)=n.dot p.val-b := by
  simp [linear,hom,normal4,four,V.dot,Fin.sum_univ_four,sub_eq_add_neg]

theorem hull_transport {S : Cell} (fin : S.Finite) (non : S.Nonempty) {x : Point} (hx : x∈hull S)
    (g : Motion) : flat (g.toEquiv x) ∈ convexHull ℝ (flat '' (g.toEquiv '' S)) := by
  classical
  let P := convexHull ℝ (flat '' (g.toEquiv '' S))
  by_contra outside
  obtain ⟨f,b,l,r⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (((fin.image _).image _).isCompact_convexHull.isClosed) outside
  obtain ⟨p,hp,maximal⟩ := Set.exists_max_image S (fun y => f (flat (g.toEquiv y))) fin non
  have bound := l _ (subset_convexHull ℝ _ (mem_image_of_mem flat (mem_image_of_mem g.toEquiv hp)))
  obtain ⟨m,c,weak,_⟩ := MetricHalfspace.affine_transport g.inv (coeff f.toLinearMap) (g.toEquiv p)
  have back (y : Point) : f (flat (g.toEquiv y)) ≤ f (flat (g.toEquiv p)) ↔ m.dot y.val ≤ c := by
    simpa only [←evaluates,Motion.inv,Equiv.symm_apply_apply,ContinuousLinearMap.coe_coe] using weak (g.toEquiv y)
  have gx := hx (normal4 m c) (fun y hy => (evaluates4 _ _ _) ▸ sub_nonpos.mpr ((back y).mp (maximal y hy)))
  rw [evaluates4,sub_nonpos] at gx
  exact (not_lt_of_ge ((back x).mpr gx)) (bound.trans r)

theorem material_cell_at_site {X : Tiling} {o : Point} (ho : site X.val o) {B : Cell}
    (hb : B ∈ X.val) (ob : o∈B) : ∃ k, corner k B o := by
  obtain ⟨A,ha,k,oa⟩ := ho
  by_cases eq : A=B
  · exact ⟨k,eq ▸ oa⟩
  obtain ⟨j,g,copy⟩ := X.property.models B hb
  have contact : o∈A∩B := ⟨(corner_peak oa).1,ob⟩
  have faces := (X.property.faceToFace A ha B hb eq).resolve_left (show (A∩B).Nonempty from ⟨o,contact⟩).ne_empty
  exact ⟨j,across_corner oa copy faces.2 inter_subset_left contact⟩

#print axioms hull_transport
#print axioms material_cell_at_site
end Census.Geometry.Recovery.Machine
