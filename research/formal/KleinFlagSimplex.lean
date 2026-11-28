import ProjectiveHull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-! Integral homogeneous flags in the scaled Klein chart. Corner columns are
future-pointing and material. A scaled integer inverse of their matrix gives
exact affine coordinates and, without a normalization convention on each
column, the signs of all four barycentric coordinates. -/
namespace Census.KleinFlagSimplex
open Projective Geometry Set

structure Data where
  corners : Fin 4 → Z4
  adj : M4
  factor : Int

namespace Data
variable (F : Data)
def W : M4 := fun i j => F.corners j i

structure Valid : Prop where
  future : ∀ j, 0 < F.corners j 3
  material : ∀ j, 7*((F.corners j 0)^2+(F.corners j 1)^2+(F.corners j 2)^2) < (F.corners j 3)^2
  positive : 0 < F.factor
  left : ∀ i j, prod F.adj F.W i j = if i=j then F.factor else 0
  right : ∀ i j, prod F.W F.adj i j = if i=j then F.factor else 0

noncomputable def point (h : F.Valid) (j : Fin 4) : Point := by
  let q := F.corners j
  have t : 0 < (q 3:ℝ) := by exact_mod_cast h.future j
  have inside : 7*((q 0:ℝ)^2+(q 1:ℝ)^2+(q 2:ℝ)^2) < (q 3:ℝ)^2 := by exact_mod_cast h.material j
  refine ⟨affine (fun k => (q k:ℝ)),?_⟩
  change 7*((q 0:ℝ)/q 3*(q 0/q 3)+(q 1:ℝ)/q 3*(q 1/q 3)+(q 2:ℝ)/q 3*(q 2/q 3))<1
  field_simp [t.ne']
  nlinarith only [inside]

theorem point_hom (h : F.Valid) (j : Fin 4) :
    hom (F.point h j).val = fun k => (F.corners j k:ℝ)/F.corners j 3 :=
  hom_affine _ (by exact_mod_cast (h.future j).ne')

noncomputable def side (i : Fin 4) (p : Point) : ℝ := mv F.adj (hom p.val) i
theorem side_as_linear (i : Fin 4) (p : Point) :
    F.side i p = linear (fun k => (F.adj i k:ℝ)) (hom p.val) := rfl

def body : Set Point := {p | ∀ i, 0 ≤ F.side i p}
def panel (r : Fin 4) : Set Point := {p | p ∈ F.body ∧ F.side r p = 0}

theorem side_point (h : F.Valid) (i j : Fin 4) :
    F.side i (F.point h j) = (if i=j then (F.factor:ℝ) else 0) / F.corners j 3 := by
  rw [side_as_linear,F.point_hom h,linear_scale]
  congr 1
  have eq := congrArg (fun n : Int => (n:ℝ)) (h.left i j)
  unfold Projective.prod W at eq
  split_ifs at eq ⊢ with hj <;> simpa [linear] using eq

theorem point_mem (h : F.Valid) (j : Fin 4) : F.point h j ∈ F.body := by
  intro i
  rw [F.side_point h]
  apply div_nonneg _ (by exact_mod_cast (h.future j).le)
  split_ifs
  · exact_mod_cast h.positive.le
  · rfl

theorem point_on_panel (h : F.Valid) (i j : Fin 4) : F.point h j ∈ F.panel i ↔ j ≠ i := by
  change (_ ∧ F.side i (F.point h j) = 0) ↔ _
  rw [F.side_point h]
  by_cases e : i = j
  · subst j
    simp [(show (F.factor:ℝ) ≠ 0 by exact_mod_cast h.positive.ne'),
      (show (F.corners i 3:ℝ) ≠ 0 by exact_mod_cast (h.future i).ne')]
  · simp [e,Ne.symm e,F.point_mem h]

theorem continuous_side (i : Fin 4) : Continuous (F.side i) := by
  have cx : Continuous (fun p : Point => p.val.x) := continuous_fst.comp flatContinuous
  have cy : Continuous (fun p : Point => p.val.y) := continuous_fst.comp (continuous_snd.comp flatContinuous)
  have cz : Continuous (fun p : Point => p.val.z) := continuous_snd.comp (continuous_snd.comp flatContinuous)
  simp only [funext (F.side_as_linear i),affineLinear,V.dot]; fun_prop

theorem closedBody : IsClosed F.body := by
  have eq : F.body = ⋂ i, {p | 0 ≤ F.side i p} := by ext; simp [body]
  rw [eq]; exact isClosed_iInter fun i => isClosed_le continuous_const (F.continuous_side i)

theorem closedPanel (r : Fin 4) : IsClosed (F.panel r) :=
  F.closedBody.inter (isClosed_eq (F.continuous_side r) continuous_const)
theorem insidePanel (r : Fin 4) : F.panel r ⊆ F.body := fun _ hp => hp.1
theorem nonemptyPanel (h : F.Valid) (r : Fin 4) : (F.panel r).Nonempty := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, j ≠ r := exists_ne r
  exact ⟨_,(F.point_on_panel h _ _).mpr hj⟩

/-- Unnormalized homogeneous coefficients, compatible with projective placement. -/
noncomputable def coeff (p : Point) (i : Fin 4) : ℝ := F.side i p / F.factor

theorem expand (h : F.Valid) (p : Point) (k : Fin 4) :
    ∑ j, F.coeff p j * (F.corners j k:ℝ) = hom p.val k := by
  have nz : (F.factor:ℝ) ≠ 0 := by exact_mod_cast h.positive.ne'
  have eq := compose_mv h.right (hom p.val) k
  calc
    _ = mv F.W (mv F.adj (hom p.val)) k / F.factor := by
      change _ = (∑ j, (F.corners j k:ℝ) * F.side j p) / F.factor
      simp only [div_eq_mul_inv,Finset.sum_mul,coeff]
      apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by rw [eq]; field_simp

noncomputable def bary (p : Point) (i : Fin 4) := F.coeff p i * (F.corners i 3:ℝ)
theorem bary_sum (h : F.Valid) (p : Point) : ∑ i, F.bary p i = 1 := F.expand h p 3
theorem bary_nonneg (h : F.Valid) {p : Point} (hp : p ∈ F.body) (i : Fin 4) : 0 ≤ F.bary p i :=
  mul_nonneg (div_nonneg (hp i) (by exact_mod_cast h.positive.le)) (by exact_mod_cast (h.future i).le)

theorem bary_expansion (h : F.Valid) (p : Point) (k : Fin 4) :
    ∑ j, F.bary p j * hom (F.point h j).val k = hom p.val k := by
  rw [← F.expand h p k]
  apply Finset.sum_congr rfl; intro j _
  simp only [F.point_hom h,bary]
  field_simp [show (F.corners j 3:ℝ) ≠ 0 by exact_mod_cast (h.future j).ne']

theorem bary_linear (h : F.Valid) (p : Point) (l : R4) :
    ∑ j, F.bary p j * linear l (hom (F.point h j).val) = linear l (hom p.val) := by
  unfold linear
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [← F.bary_expansion h p k, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

private theorem sides_of_hull (h : F.Valid) {s : Set (Fin 4)} {p : Point}
    (hull : p ∈ Projective.hull (F.point h '' s)) :
    p ∈ F.body ∧ ∀ r ∉ s, F.side r p = 0 := by
  have formNeg (i : Fin 4) (z : Point) : linear (fun k => -(F.adj i k:ℝ)) (hom z.val) = -F.side i z := by
    simp only [linear,side,mv,neg_mul,Finset.sum_neg_distrib]
  have pos (i : Fin 4) : 0 ≤ F.side i p := by
    have b := hull (fun k => -(F.adj i k:ℝ)) (by
      rintro _ ⟨j,_,rfl⟩; rw [formNeg]; exact neg_nonpos.mpr (F.point_mem h j i))
    rw [formNeg] at b; linarith
  refine ⟨pos,?_⟩
  intro r hr
  apply le_antisymm _ (pos r)
  apply hull (fun k => (F.adj r k:ℝ))
  rintro _ ⟨j,hj,rfl⟩
  rw [← F.side_as_linear,F.side_point h]
  simp [show r ≠ j from fun e => hr (e ▸ hj)]

private theorem hull_of_sides (h : F.Valid) {s : Set (Fin 4)} {p : Point}
    (hp : p ∈ F.body) (missing : ∀ r ∉ s, F.side r p = 0) :
    p ∈ Projective.hull (F.point h '' s) := by
  intro l bound
  rw [← F.bary_linear h]
  apply Finset.sum_nonpos; intro j _
  by_cases hj : j ∈ s
  · exact mul_nonpos_of_nonneg_of_nonpos (F.bary_nonneg h hp j) (bound _ ⟨j,hj,rfl⟩)
  · simp [bary,coeff,missing j hj]

theorem face_hull (h : F.Valid) (s : Set (Fin 4)) :
    Projective.hull (F.point h '' s) = {p | p ∈ F.body ∧ ∀ r ∉ s, F.side r p = 0} := by
  ext p; exact ⟨F.sides_of_hull h,fun z => F.hull_of_sides h z.1 z.2⟩

theorem body_hull (h : F.Valid) : F.body = Projective.hull (range (F.point h)) := by
  simpa [F.face_hull h] using (F.face_hull h univ).symm
theorem panel_hull (h : F.Valid) (r : Fin 4) : F.panel r = Projective.hull (F.point h '' {j | j ≠ r}) := by
  ext p; simp [F.face_hull h,panel]
  
private noncomputable def plane (i : Fin 4) (q : Triple) : ℝ :=
  (F.adj i 0:ℝ)*q.1 + (F.adj i 1:ℝ)*q.2.1 + (F.adj i 2:ℝ)*q.2.2 + F.adj i 3

private theorem side_plane (i : Fin 4) (p : Point) : F.side i p = F.plane i (flat p) := by
  rw [F.side_as_linear,affineLinear]; rfl

private theorem flatBody_convex : Convex ℝ (flat '' F.body) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb hab
  have inside := ballConvex (kleinEquiv p).property (kleinEquiv q).property ha hb hab
  let z := kleinEquiv.symm ⟨_,inside⟩
  refine ⟨z,?_,rfl⟩
  intro i
  have ep : F.side i z = a*F.side i p + b*F.side i q := by
    simp only [F.side_plane,plane]
    change _ * (a*p.val.x+b*q.val.x) + _ * (a*p.val.y+b*q.val.y) +
      _ * (a*p.val.z+b*q.val.z) + _ = _
    simp only [flat,xyz]
    linear_combination -(F.adj i 3:ℝ) * hab
  rw [ep]; exact add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))

/-- The actual Euclidean convex hull in the Klein coordinate chart. -/
theorem flatBody (h : F.Valid) :
    flat '' F.body = convexHull ℝ (range (fun j => flat (F.point h j))) := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    apply mem_convexHull_of_exists_fintype (s := range (fun j => flat (F.point h j))) (F.bary p) (fun j => flat (F.point h j))
      (F.bary_nonneg h hp) (F.bary_sum h p) (fun j => ⟨j,rfl⟩)
    have ex := F.bary_expansion h p 0
    have ey := F.bary_expansion h p 1
    have ez := F.bary_expansion h p 2
    simp only [Fin.sum_univ_four] at ex ey ez ⊢
    exact Prod.ext ex (Prod.ext ey ez)
  · apply convexHull_min _ F.flatBody_convex
    rintro _ ⟨j,rfl⟩
    exact ⟨_,F.point_mem h j,rfl⟩

theorem compact (h : F.Valid) : IsCompact F.body := by
  rw [(MetricSpace.isometry_induced flat flat_inj).isEmbedding.isCompact_iff, F.flatBody h]
  exact (finite_range _).isCompact_convexHull

theorem connected (h : F.Valid) : IsPreconnected F.body := by
  rw [← (MetricSpace.isometry_induced flat flat_inj).isEmbedding.isInducing.isPreconnected_image,
    F.flatBody h]
  exact (convex_convexHull ℝ _).isPreconnected

/-- A corner correspondence is an integer cross-product test in homogeneous
coordinates. The validity of the placement supplies a positive image time. -/
theorem map_point (h : F.Valid) {T : Data} (t : T.Valid) {P : Placement} (v : P.Valid)
    (j k : Fin 4) (matchCorner : ∀ u : Fin 4,
       imv P.forward (F.corners j) u * T.corners k 3 =
       T.corners k u * imv P.forward (F.corners j) 3) :
    (P.motion v).toEquiv (F.point h j) = T.point t k := by
  let q := F.corners j
  have st : (q 3:ℝ) ≠ 0 := by exact_mod_cast (h.future j).ne'
  have image (i : Fin 4) :
      mv P.forward (hom (F.point h j).val) i = (imv P.forward q i:ℝ)/(q 3:ℝ) := by
    rw [F.point_hom h]; unfold mv imv
    simp [q,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  have raw : (imv P.forward q 3:ℝ) ≠ 0 := by
    have nz := time_ne v.forwardSim (F.point h j)
    rw [image] at nz
    exact (div_ne_zero_iff.mp nz).1
  have cornerTime : (T.corners k 3:ℝ) ≠ 0 := by exact_mod_cast (t.future k).ne'
  have same (i : Fin 4) :
      hom ((P.motion v).toEquiv (F.point h j)).val i = hom (T.point t k).val i := by
    change hom (act v.forwardSim (F.point h j)).val i = _
    rw [act_hom,T.point_hom t]
    simp only [image,div_div_div_cancel_right₀ st]
    rw [div_eq_div_iff raw cornerTime]
    exact_mod_cast matchCorner i
  exact flat_inj (Prod.ext (same 0) (Prod.ext (same 1) (same 2)))

/-- Equality of the generating vertices transports even lower-dimensional faces. -/
theorem image_face_hull (h : F.Valid) {T : Data} (t : T.Valid) {P : Placement} (v : P.Valid)
    (s : Set (Fin 4)) (matchPoints : ∀ j ∈ s, (P.motion v).toEquiv (F.point h j) = T.point t j) :
    (P.motion v).toEquiv '' Projective.hull (F.point h '' s) = Projective.hull (T.point t '' s) := by
  rw [Projective.image_hull v]
  congr 1; ext p; constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
    exact ⟨j,hj,(matchPoints j hj).symm⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,⟨j,hj,rfl⟩,matchPoints j hj⟩

/-- Shared corner tests imply equality of the full closed geometric facets. -/
theorem image_panel (h : F.Valid) {T : Data} (t : T.Valid) {P : Placement} (v : P.Valid)
    (r : Fin 4) (matchPoints : ∀ j, j ≠ r → (P.motion v).toEquiv (F.point h j) = T.point t j) :
    (P.motion v).toEquiv '' F.panel r = T.panel r := by
  rw [F.panel_hull h,T.panel_hull t]
  exact F.image_face_hull h t v _ matchPoints

theorem ridge_hull (h : F.Valid) (r u : Fin 4) :
    F.panel r ∩ F.panel u = Projective.hull (F.point h '' {j | j ≠ r ∧ j ≠ u}) := by
  rw [F.face_hull h]
  ext p
  change ((p ∈ F.body ∧ F.side r p = 0) ∧ (p ∈ F.body ∧ F.side u p = 0)) ↔
    (p ∈ F.body ∧ ∀ j, ¬(j ≠ r ∧ j ≠ u) → F.side j p = 0)
  constructor
  · rintro ⟨⟨hp,hr⟩,_,hu⟩
    refine ⟨hp,?_⟩
    intro j hj
    by_cases er : j = r
    · simpa [er] using hr
    · have eu : j = u := by by_contra ne; exact hj ⟨er,ne⟩
      simpa [eu] using hu
  · rintro ⟨hp,eq⟩
    exact ⟨⟨hp,eq r (by simp)⟩,hp,eq u (by simp)⟩

theorem image_ridge (h : F.Valid) {T : Data} (t : T.Valid) {P : Placement} (v : P.Valid)
    (r u : Fin 4) (matchPoints : ∀ j, j ≠ r → (P.motion v).toEquiv (F.point h j) = T.point t j) :
    (P.motion v).toEquiv '' (F.panel r ∩ F.panel u) = T.panel r ∩ T.panel u := by
  rw [F.ridge_hull h,T.ridge_hull t]
  exact F.image_face_hull h t v _ (fun j hj => matchPoints j hj.1)

theorem noCommon (h : F.Valid) (p : Point) (_hp : p ∈ F.body) : ∃ r, p ∉ F.panel r := by
  by_contra! all
  have zero (j : Fin 4) : F.side j p = 0 := (all j).2
  have sum := F.bary_sum h p
  simp [bary,coeff,zero] at sum

#print axioms image_ridge
#print axioms noCommon
#print axioms map_point
#print axioms image_panel

#print axioms compact
#print axioms connected

#print axioms face_hull
end Data
end Census.KleinFlagSimplex
