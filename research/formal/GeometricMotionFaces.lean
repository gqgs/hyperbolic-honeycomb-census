import ChamberNearestKlein
import Mathlib.Data.Real.Sqrt

/-! A distance-preserving ambient motion in the Klein model carries every
proper exposed face to a proper exposed face. Normalize an affine support
functional as a comparison of two positive weighted distance cosines.
The comparison transports metrically and is affine in the target chart. -/
namespace Census.Geometry.MetricHalfspace
open Set

private noncomputable def length (u : Point) := Real.sqrt (1-7*u.val.dot u.val)
private noncomputable def polar (u x : Point) := (1-7*u.val.dot x.val)/length u
private theorem lenPos (u : Point) : 0<length u := Real.sqrt_pos.mpr (sub_pos.mpr u.property)
private theorem pos (u x : Point) : 0<polar u x := div_pos (ChamberNearest.Klein.mixedPositive _ _) (lenPos u)
private theorem square (u x : Point) : (polar u x)^2 = coshSq u x*(1-7*x.val.dot x.val) := by
  have s : (length u)^2=1-7*u.val.dot u.val := Real.sq_sqrt (sub_pos.mpr u.property).le
  rw [polar,div_pow,s,coshSq]
  field_simp [(sub_pos.mpr x.property).ne',(sub_pos.mpr u.property).ne']

private theorem compare {u v x : Point} {w : ℝ} (hw : 0 < w) :
    w*polar u x ≤ polar v x ↔ w^2*coshSq u x ≤ coshSq v x := by
  rw [← sq_le_sq₀ (mul_pos hw (pos u x)).le (pos v x).le,mul_pow,square,square,← mul_assoc]
  exact mul_le_mul_iff_left₀ (sub_pos.mpr x.property)

private theorem compare_eq {u v x : Point} {w : ℝ} (hw : 0 < w) :
    w*polar u x = polar v x ↔ w^2*coshSq u x = coshSq v x := by
  rw [← sq_eq_sq₀ (mul_pos hw (pos u x)).le (pos v x).le,mul_pow,square,square,← mul_assoc]
  exact mul_left_inj' (sub_pos.mpr x.property).ne'

private noncomputable def normal (u v : Point) (w : ℝ) : V :=
  ⟨7*(v.val.x/length v-w*u.val.x/length u),7*(v.val.y/length v-w*u.val.y/length u),
   7*(v.val.z/length v-w*u.val.z/length u)⟩
private noncomputable def bound (u v : Point) (w : ℝ) := 1/length v-w/length u
private theorem lin (u v x : Point) (w : ℝ) :
    polar v x - w*polar u x = bound u v w-(normal u v w).dot x.val := by
  unfold polar normal bound V.dot
  ring

private noncomputable def scale (n : V) := 10*(1+n.dot n)
private theorem norm_nonneg (n : V) : 0 ≤ n.dot n := by unfold V.dot; nlinarith [sq_nonneg n.x,sq_nonneg n.y,sq_nonneg n.z]
private theorem scalePos (n : V) : 0 < scale n := by have h := norm_nonneg n; unfold scale; positivity
private noncomputable def toward (n : V) : Point := ⟨⟨n.x/scale n,n.y/scale n,n.z/scale n⟩,by
  change 7*((n.x/scale n)*(n.x/scale n)+(n.y/scale n)*(n.y/scale n)+(n.z/scale n)*(n.z/scale n))<1
  have eq : (n.x/scale n)*(n.x/scale n)+(n.y/scale n)*(n.y/scale n)+(n.z/scale n)*(n.z/scale n) =
      n.dot n/(scale n)^2 := by unfold V.dot; ring
  rw [eq,← mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos (scalePos n))]
  have h := norm_nonneg n
  unfold scale
  nlinarith only [h,sq_nonneg (n.dot n)]⟩

private theorem tiny (n : V) (x : Point) : (toward n).val.dot x.val = n.dot x.val/scale n := by
  unfold toward V.dot
  ring

private theorem base (x : Point) : polar origin x = 1 := by simp [polar,length,origin,V.dot]
private theorem source_le (n : V) (z x : Point) :
    polar (toward n) z * polar origin x ≤ polar (toward n) x ↔ n.dot x.val ≤ n.dot z.val := by
  rw [base,mul_one,polar,polar,div_le_div_iff_of_pos_right (lenPos _),tiny,tiny]
  rw [sub_le_sub_iff_left,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<7),
    div_le_div_iff_of_pos_right (scalePos n)]

/-- Transport both a closed halfspace and its bounding plane through a material point. -/
theorem affine_transport (g : Motion) (n : V) (z : Point) : ∃ m : V, ∃ c : ℝ,
    (∀ x : Point, n.dot x.val ≤ n.dot z.val ↔ m.dot (g.toEquiv x).val ≤ c) ∧
    (∀ x : Point, n.dot x.val = n.dot z.val ↔ m.dot (g.toEquiv x).val = c) := by
  let u := g.toEquiv origin
  let v := g.toEquiv (toward n)
  let w := polar (toward n) z
  have hw : 0<w := pos _ _
  have transported (x : Point) : n.dot x.val ≤ n.dot z.val ↔ (normal u v w).dot (g.toEquiv x).val ≤ bound u v w := by
    calc
      n.dot x.val ≤ n.dot z.val ↔ w*polar origin x ≤ polar (toward n) x := by exact (source_le n z x).symm
      _ ↔ w^2*coshSq origin x ≤ coshSq (toward n) x := compare hw
      _ ↔ w^2*coshSq u (g.toEquiv x) ≤ coshSq v (g.toEquiv x) := by simp only [u,v,g.metric]
      _ ↔ w*polar u (g.toEquiv x) ≤ polar v (g.toEquiv x) := (compare hw).symm
      _ ↔ _ := by have eq := lin u v (g.toEquiv x) w; constructor <;> intro h <;> linarith only [eq,h]
  have on (x : Point) : n.dot x.val=n.dot z.val ↔ (normal u v w).dot (g.toEquiv x).val = bound u v w := by
    have src : n.dot x.val=n.dot z.val ↔ w*polar origin x=polar (toward n) x := by
      rw [base,mul_one,le_antisymm_iff,le_antisymm_iff]
      exact and_congr (by simpa only [base,mul_one] using (source_le n z x).symm)
        (by simpa only [base,mul_one] using (source_le n x z).symm)
    calc
      n.dot x.val=n.dot z.val ↔ w*polar origin x=polar (toward n) x := src
      _ ↔ w^2*coshSq origin x=coshSq (toward n) x := compare_eq hw
      _ ↔ w^2*coshSq u (g.toEquiv x)=coshSq v (g.toEquiv x) := by simp only [u,v,g.metric]
      _ ↔ w*polar u (g.toEquiv x)=polar v (g.toEquiv x) := (compare_eq hw).symm
      _ ↔ _ := by have eq := lin u v (g.toEquiv x) w; constructor <;> intro h <;> linarith only [eq,h]
  exact ⟨normal u v w,bound u v w,transported,on⟩

/-- No linearity or projective representation of the given motion is assumed. -/
theorem face_image (g : Motion) {A F : Cell} (h : face A F) :
    face (g.toEquiv '' A) (g.toEquiv '' F) := by
  obtain ⟨hne,proper,n,b,support,level⟩ := h
  obtain ⟨z,hz⟩ := hne
  have zv : n.dot z.val=b := by rw [level] at hz; exact hz.2
  obtain ⟨m,c,transported,on⟩ := affine_transport g n z
  rw [zv] at transported on
  refine ⟨⟨g.toEquiv z,z,hz,rfl⟩,fun e => proper (Set.image_injective.mpr g.toEquiv.injective e),
    m,c,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (transported x).mp (support x hx)
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [level] at hx
      exact ⟨⟨x,hx.1,rfl⟩,(on x).mp hx.2⟩
    · rintro ⟨⟨x,hx,rfl⟩,eq⟩
      exact ⟨x,level ▸ ⟨hx,(on x).mpr eq⟩,rfl⟩

#print axioms face_image
end Census.Geometry.MetricHalfspace
