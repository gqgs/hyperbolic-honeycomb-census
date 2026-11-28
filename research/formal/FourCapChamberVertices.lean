import FourCapChamber
import Mathlib.Analysis.Convex.Extreme
import Mathlib.SetTheory.Cardinal.Finite

namespace Census.FourCap
open Geometry Set

/-- For a finite intersection of affine half-spaces, a point is extreme iff
its active walls isolate it inside the polyhedron. The proof extrapolates a
short distance away from any competing point which shares every active wall. -/
theorem extreme_iff_active_unique {I E : Type*} [Fintype I] [Nonempty I]
    [AddCommGroup E] [Module ℝ E] (g : I → E → ℝ)
    (aff : ∀ i a b x y, a + b = 1 → g i (a • x + b • y) = a*g i x + b*g i y)
    (x : E) (hx : ∀ i, 0 ≤ g i x) :
    x ∈ ({q | ∀ i, 0 ≤ g i q} : Set E).extremePoints ℝ ↔
    ∀ y, (∀ i, 0 ≤ g i y) → (∀ i, g i x = 0 → g i y = 0) → y = x := by
  classical
  constructor
  · intro extreme y hy shared
    let step (i : I) : ℝ := if g i x = 0 then 1 else g i x/(1+g i y)
    have positive (i : I) : 0 < step i := by
      dsimp [step]; split_ifs with h
      · norm_num
      · exact div_pos (lt_of_le_of_ne (hx i) (Ne.symm h)) (by linarith [hy i])
    obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ step Finset.univ_nonempty
    let t := step j
    have ht : 0 < t := positive j
    let z := (1+t) • x + (-t) • y
    have hz : ∀ i, 0 ≤ g i z := by
      intro i
      dsimp only [z]; rw [aff _ _ _ _ _ (by ring)]
      by_cases h : g i x = 0
      · simp [h,shared i h]
      · have lim := least i (Finset.mem_univ i)
        change t ≤ step i at lim
        simp only [step,if_neg h] at lim
        have prod := (le_div_iff₀ (by linarith [hy i] : 0 < 1+g i y)).mp lim
        nlinarith only [prod,ht,mul_nonneg ht.le (hx i)]
    refine extreme.2 hy hz ⟨t/(1+t),1/(1+t),div_pos ht (by linarith),one_div_pos.mpr (by linarith),?_,?_⟩
    · field_simp; ring
    · have den : (1+t) ≠ 0 := by linarith
      change _ + (1/(1+t)) • ((1+t) • x + (-t) • y) = x
      rw [smul_add, smul_smul, smul_smul]
      have one : 1/(1+t)*(1+t) = 1 := by field_simp
      have zero : t/(1+t) + 1/(1+t)*(-t) = 0 := by field_simp; ring
      rw [one,one_smul,add_left_comm,← add_smul,zero,zero_smul,add_zero]
  · intro unique
    refine ⟨hx,?_⟩
    rintro y hy z hz ⟨a,b,ha,hb,hab,e⟩
    apply unique y hy
    intro i active
    have eq := aff i a b y z hab
    rw [e,active] at eq
    by_contra ne
    have gy : 0 < g i y := lt_of_le_of_ne (hy i) (Ne.symm ne)
    linarith only [eq, mul_pos ha gy, mul_nonneg hb.le (hz i)]

private theorem affine_coordinate_gap (i : Fin 6) (a b : ℝ) (x y : Triple) (hab : a+b=1) :
    gapV i (vec (a • x + b • y)) = a*gapV i (vec x) + b*gapV i (vec y) := by
  simp only [gapV_coordinates,vec]
  change _ * (a*x.1+b*y.1) + _ * (a*x.2.1+b*y.2.1) + _ * (a*x.2.2+b*y.2.2) + _ = _
  linear_combination -(row i 3:ℝ) * hab

theorem extreme_points : polytope.extremePoints ℝ = range (fun c => flat (cornerPoint c)) := by
  ext q; constructor
  · intro h
    have hq : q ∈ polytope := h.1
    let p := embedPolytope ⟨q,hq⟩
    obtain ⟨c,all⟩ := active_subset_corner (p:=p) hq
    have unique := (extreme_iff_active_unique (fun i q => gapV i (vec q))
      affine_coordinate_gap q hq).mp h
    exact ⟨c,unique (flat (cornerPoint c)) (corner_mem c) (fun i hi => (corner_incidence i c).mpr (all i hi))⟩
  · rintro ⟨c,rfl⟩
    apply (extreme_iff_active_unique (fun i q => gapV i (vec q)) affine_coordinate_gap
      (flat (cornerPoint c)) (corner_mem c)).mpr
    intro y hy shared
    let p := embedPolytope ⟨y,hy⟩
    have eq := corner_unique c p (fun j =>
      shared (cornerWalls c j) ((corner_incidence _ c).mpr ⟨j,rfl⟩))
    exact congrArg flat eq

theorem corners_distinct : Function.Injective (fun c => flat (cornerPoint c)) := by
  intro a b e
  have pt := flat_inj e
  have distinguish : ∀ c d : Fin 8, (∀ i : Fin 6, (∃ j, cornerWalls c j = i) ↔
      (∃ j, cornerWalls d j = i)) → c=d := by decide +kernel
  exact distinguish a b (fun i => by
    change i ∈ range (cornerWalls a) ↔ i ∈ range (cornerWalls b)
    rw [← corner_incidence, ← corner_incidence, pt])

theorem extreme_count : Nat.card (polytope.extremePoints ℝ) = 8 := by
  rw [extreme_points,← Nat.card_congr (Equiv.ofInjective _ corners_distinct)]
  simp

#print axioms extreme_count
#print axioms extreme_points
#print axioms corners_distinct
end Census.FourCap
