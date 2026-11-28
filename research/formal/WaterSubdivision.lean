import WaterCells
namespace Census.Waterman
open Geometry Set SiteSolids Projective
open scoped BigOperators

/-- Subdivide a triangle cone by its interior ray c, then bisect each
remaining pair along the sum of its two generators. -/
theorem flagInequality (a c : Fin 3 → ℝ) (ac : ∀ k, 0 ≤ a k) (cc : ∀ k, 0 < c k)
    (d : Fin 3 → Fin 3 → ℝ) (edge : ∀ i, d i i ≤ 0)
    (polygon : ∀ i j, i ≠ j → d i i+d i j ≤ 0)
    (center : ∀ i, ∑ k, c k*d i k ≤ 0) : ∃ i, ∑ k, a k*d i k ≤ 0 := by
  obtain ⟨k,_,least⟩ := Finset.univ.exists_min_image (fun j => a j / c j) Finset.univ_nonempty
  let r := a k / c k
  have hr : 0 ≤ r := div_nonneg (ac k) (cc k).le
  let b j := a j-r*c j
  have zero : b k = 0 := by dsimp [b,r]; field_simp [(cc k).ne']; ring
  have nn' (j) : 0 ≤ b j := sub_nonneg.mpr ((le_div_iff₀ (cc j)).mp (least j (Finset.mem_univ _)))
  have choose (i j k' : Fin 3) (bk : b k'=0) (bji : b j ≤ b i)
      (ne : i ≠ j) (split3 : ∀ h : Fin 3 → ℝ, ∑ t, h t = h i+h j+h k') :
      ∑ t, a t*d i t ≤ 0 := by
    have ae (t) : a t = b t+r*c t := by dsimp [b]; ring
    have eq : ∑ t, a t*d i t =
        (b i-b j)*d i i + b j*(d i i+d i j)+r*(∑ t,c t*d i t) := by
      rw [split3,split3]; simp only [ae i,ae j,ae k',bk]; ring
    rw [eq]
    exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bji) (edge i))
      (mul_nonpos_of_nonneg_of_nonpos (nn' j) (polygon i j ne)))
      (mul_nonpos_of_nonneg_of_nonpos hr (center i))
  fin_cases k
  · rcases le_total (b 2) (b 1) with h|h
    · exact ⟨1,choose 1 2 0 zero h (by decide) (by intro h; rw [Fin.sum_univ_three]; ring)⟩
    · exact ⟨2,choose 2 1 0 zero h (by decide) (by intro h; rw [Fin.sum_univ_three]; ring)⟩
  · rcases le_total (b 2) (b 0) with h|h
    · exact ⟨0,choose 0 2 1 zero h (by decide) (by intro h; rw [Fin.sum_univ_three]; ring)⟩
    · exact ⟨2,choose 2 0 1 zero h (by decide) (by intro h; rw [Fin.sum_univ_three]; ring)⟩
  · rcases le_total (b 1) (b 0) with h|h
    · exact ⟨0,choose 0 1 2 zero h (by decide) (by intro h; rw [Fin.sum_univ_three])⟩
    · exact ⟨1,choose 1 0 2 zero h (by decide) (by intro h; rw [Fin.sum_univ_three]; ring)⟩

def ray (f : Fin 56) (k : Fin 3) := setup4.fan.ray f k
def sideDir (f : Fin 56) (k : Fin 3) : T Int :=
  let v := ray f k
  (v.1/3,v.2.1/3,v.2.2/3)
def addT {A : Type*} [Add A] (x y : T A) : T A := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def timesT {A : Type*} [Mul A] (x : T A) (c : A) : T A := (x.1*c,x.2.1*c,x.2.2*c)
def total : List (H Int) → H Int
  | [] => ((0,0,0),0)
  | v::rs => (addT v.1 (total rs).1,v.2+(total rs).2)
def polygonSites (f : Fin 56) (i j : Fin 3) :=
  ((waterRow f).vertices).filter fun v => SiteFan.idet (ray f i) (ray f j) v.1 == 0
def mean (f : Fin 56) := total (waterRow f).vertices

def baryTest (f : Fin 56) (i : Fin 3) :=
  let a := ray f 0; let b := ray f 1; let c := ray f 2; let m := (mean f).1
  let num := SiteFan.triple (SiteFan.idet m b c) (SiteFan.idet a m c) (SiteFan.idet a b m) i
  num * SiteFan.idet a b c > 0
instance (f i) : Decidable (baryTest f i) := Int.decLt _ _
def subTest (f : Fin 56) : Bool := decide (∀ i : Fin 3,
  let u := sideDir f i
  dot u u = 9 ∧ ray f i = timesT u 3 ∧ (u,8) ∈ (waterRow f).vertices ∧
  dot u (mean f).1 = (mean f).2 ∧ baryTest f i ∧
  ∀ j : Fin 3, i ≠ j →
    let p := total (polygonSites f i j); let v := addT (ray f i) (ray f j)
    0 < p.2 ∧ 0 < dot u v ∧ timesT p.1 (dot u v) = timesT v p.2)

theorem subdivisionTest (f : Fin 56) : subTest f = true := by fin_cases f <;> decide +kernel

/-- Cramer's rule in the original three rays, tested against an arbitrary spatial functional. -/
theorem expandLinear (f : Fin 56) (n x : T ℝ) :
    dot n x = ∑ k, setup4.fan.coeff f x k * dot n (castT (ray f k)) := by
  have hd : SiteFan.det (setup4.fan.v f 0) (setup4.fan.v f 1) (setup4.fan.v f 2) ≠ 0 := by
    unfold SiteFan.Data.v; rw [SiteFan.cast_det]; exact_mod_cast SiteFan.cert4.independent f
  rw [Fin.sum_univ_three]
  change dot n x = _ * dot n (setup4.fan.v f 0)+_ * dot n (setup4.fan.v f 1)+_ * dot n (setup4.fan.v f 2)
  simp only [SiteFan.Data.coeff,SiteFan.triple,Fin.isValue,ite_true,ite_false,show (1:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  field_simp [hd]
  unfold dot SiteFan.det
  ring

theorem meanInterior (f : Fin 56) (i : Fin 3) :
    0 < setup4.fan.coeff f (castT (mean f).1) i := by
  have h := ((of_decide_eq_true (subdivisionTest f)) i).2.2.2.2.1
  change 0 < _ * _ at h
  apply div_pos_iff.mpr
  apply mul_pos_iff.mp
  unfold SiteFan.Data.v
  change 0 < SiteFan.triple (SiteFan.det (SiteFan.castV (mean f).1) _ _)
    (SiteFan.det _ (SiteFan.castV (mean f).1) _) (SiteFan.det _ _ (SiteFan.castV (mean f).1)) i * _ 
  simp only [SiteFan.cast_det]
  fin_cases i <;> simp only [SiteFan.triple,Fin.isValue] at h ⊢ <;> exact_mod_cast h

#print axioms flagInequality
#print axioms subdivisionTest
end Census.Waterman
