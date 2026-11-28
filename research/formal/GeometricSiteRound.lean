import GeometricSiteTangent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Explicit global linear normalization of the arbitrary-site tangent form
to the ordinary Euclidean dot product. -/
namespace Census.Geometry.Recovery.SiteSphere
open Orientation
def RoundSphere := {z : Triple // dot z z=1}
instance : TopologicalSpace RoundSphere := inferInstanceAs (TopologicalSpace (Subtype _))

private noncomputable def coeff (o : Point) : ℝ := 7/(radius o*(1+radius o))
private theorem scalar (o : Point) :
    7*(2*coeff o+(coeff o)^2*o.val.dot o.val)=49/(1-7*o.val.dot o.val) := by
  let r := radius o
  have hr : 0<r := radius_pos o
  have eq : r^2=1-7*o.val.dot o.val := radius_sq o
  change 7*(2*(7/(r*(1+r)))+(7/(r*(1+r)))^2*o.val.dot o.val)=_
  rw [←eq]
  field_simp [hr.ne',show 1+r≠0 by linarith]
  nlinarith only [eq]

noncomputable def roundMap (o : Point) : Triple →ₗ[ℝ] Triple :=
  Real.sqrt 7 • (LinearMap.id + coeff o • (dotMap o.val).smulRight (flat o))

theorem round_inner (o : Point) (d e : Triple) : dot (roundMap o d) (roundMap o e)=form o d e := by
  have dag (v : Triple) (a b r : ℝ) :
      dot (r • (d+a • v)) (r • (e+b • v)) =
        r^2*(dot d e+a*dot v e+b*dot v d+a*b*dot v v) := by simp [dot]; ring
  let x := flat o
  let b := coeff o
  have val (v : Triple) : roundMap o v=Real.sqrt 7 • (v+(b*dot x v) • x) := by
    change Real.sqrt 7 • (v+b • ((dotMap o.val v) • x))=_
    rw [smul_smul]
    rfl
  rw [val,val,dag x,Real.sq_sqrt (by norm_num : (0:ℝ)≤7)]
  change _=7*dot d e+(49/(1-7*o.val.dot o.val))*dot x d*dot x e
  rw [←scalar]
  change _=7*dot d e+7*(2*b+b^2*(dot x x))*dot x d*dot x e
  ring

noncomputable def roundEquiv (o : Point) : Triple ≃L[ℝ] Triple := by
  let L := roundMap o
  have ker : LinearMap.ker L=⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    by_contra bad
    have eq := round_inner o v v
    change dot (L v) (L v)=form o v v at eq
    rw [h] at eq
    exact (positive o bad).ne' (by simpa [dot] using eq.symm)
  have inj := LinearMap.ker_eq_bot.mp ker
  exact (LinearEquiv.ofBijective L ⟨inj,LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv

/-- The tangent sphere is identified with the standard Cartesian unit sphere.
The same map preserves all its ray inner products. -/
noncomputable def roundSphere (o : Point) : Sphere o ≃ₜ RoundSphere where
  toFun v := ⟨roundEquiv o v.val,(round_inner o v.val v.val).trans v.property⟩
  invFun w := ⟨(roundEquiv o).symm w.val,by
    rw [←round_inner]
    change dot (roundEquiv o ((roundEquiv o).symm w.val)) (roundEquiv o ((roundEquiv o).symm w.val))=1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact w.property⟩
  left_inv v := Subtype.ext ((roundEquiv o).symm_apply_apply _)
  right_inv w := Subtype.ext ((roundEquiv o).apply_symm_apply _)
  continuous_toFun := ((roundEquiv o).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((roundEquiv o).symm.continuous.comp continuous_subtype_val).subtype_mk _

#print axioms round_inner
#print axioms roundSphere
end Census.Geometry.Recovery.SiteSphere
