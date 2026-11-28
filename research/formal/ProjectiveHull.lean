import Projective
namespace Census.Projective
open Geometry Set

def hull (S : Set Point) : Set Point :=
  {x | ∀ l : R4, (∀ y ∈ S, linear l (hom y.val) ≤ 0) → linear l (hom x.val) ≤ 0}

theorem affineLinear (l : R4) (p : V) : linear l (hom p) =
    (V.mk (l 0) (l 1) (l 2)).dot p + l 3 := by
  simp [linear,hom,four,Fin.sum_univ_four,V.dot]

theorem solid_hull (k : Kind) : solid k = hull {y | seed k y} := by
  ext x; constructor
  · intro h l hl
    rw [affineLinear]
    have b := h (V.mk (l 0) (l 1) (l 2)) (-(l 3)) (fun y hy => by
      have := hl y hy; rw [affineLinear] at this; linarith)
    linarith
  · intro h n b hn
    let l : R4 := four n.x n.y n.z (-b)
    have e (y : Point) : linear l (hom y.val) = n.dot y.val - b := by
      simp [linear,hom,l,four,V.dot,Fin.sum_univ_four,sub_eq_add_neg]
    have := h l (fun y hy => by rw [e]; exact sub_nonpos.mpr (hn y hy))
    rw [e] at this; exact sub_nonpos.mp this

theorem linear_act {A m} (s : Sim A m) (l : R4) (x : Point) :
    linear l (hom (act s x).val) = linear (pull A l) (hom x.val) / mv A (hom x.val) 3 := by
  rw [act_hom,linear_scale,linear_mv]

theorem maps_hull {A m} (s : Sim A m) (S : Set Point) {x : Point} (hx : x ∈ hull S) :
    act s x ∈ hull (act s '' S) := by
  intro l hl
  rw [linear_act]
  apply div_nonpos_of_nonpos_of_nonneg _ (time_pos s x).le
  apply hx
  intro y hy
  have b := hl (act s y) ⟨y,hy,rfl⟩
  rw [linear_act] at b
  simpa using (div_le_iff₀ (time_pos s y)).mp b

theorem image_hull {P : Placement} (p : P.Valid) (S : Set Point) :
    (P.motion p).toEquiv '' hull S = hull ((P.motion p).toEquiv '' S) := by
  ext x; constructor
  · rintro ⟨y,hy,rfl⟩; exact maps_hull p.forwardSim S hy
  · intro hx
    let g := (P.motion p).toEquiv
    have inv := maps_hull p.backwardSim (g '' S) hx
    change g.symm x ∈ hull (g.symm '' (g '' S)) at inv
    rw [Equiv.symm_image_image] at inv
    exact ⟨g.symm x,inv,g.apply_symm_apply x⟩

abbrev Z4 := Fin 4 → Int
def raw (k : Kind) (z : Z3) : Z4 := four z.1 z.2.1 z.2.2 (zDen k)
def imv (A : M4) (q : Z4) (i : Fin 4) : Int := ∑ j, A i j * q j
def rawImage (P : Placement) (k : Kind) (z : Z3) := imv P.forward (raw k z)

theorem seedHom (k : Kind) (z : Z3) (hz : z ∈ sites k) :
    hom (placedSite k z hz).val = fun i => (raw k z i : ℝ) / denom k := by
  funext i; fin_cases i <;> simp [raw,placedSite,coord,hom,four,denominatorCast,ne_of_gt (denomPositive k)]

theorem mv_seed (A : M4) (k : Kind) (z : Z3) (hz : z ∈ sites k) (i : Fin 4) :
    mv A (hom (placedSite k z hz).val) i = (imv A (raw k z) i : ℝ) / denom k := by
  rw [seedHom]
  simp [mv,imv,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem rawTime_pos {P : Placement} (p : P.Valid) (k : Kind) (z : Z3) (hz : z ∈ sites k) :
    0 < rawImage P k z 3 := by
  have good := time_pos p.forwardSim (placedSite k z hz)
  rw [mv_seed] at good
  have := (div_pos_iff_of_pos_right (denomPositive k)).mp good
  exact_mod_cast this

theorem placedHom {P : Placement} (p : P.Valid) (k : Kind) (z : Z3) (hz : z ∈ sites k) (i : Fin 4) :
    hom ((P.motion p).toEquiv (placedSite k z hz)).val i =
    (rawImage P k z i : ℝ) / (rawImage P k z 3 : ℝ) := by
  change hom (act p.forwardSim _).val i = _
  rw [act_hom]; simp only [mv_seed]
  exact div_div_div_cancel_right₀ (ne_of_gt (denomPositive k)) _ _

#print axioms image_hull
end Census.Projective
