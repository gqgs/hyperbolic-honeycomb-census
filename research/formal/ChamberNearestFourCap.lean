import FourCapChamber
import ChamberNearest

namespace Census.FourCap
open Geometry Projective ChamberNearest

/-- Squared distance from any center to the reflected site; the affine
time-coordinate denominators cancel exactly. -/
theorem coshSq_mirror (i : Fin 6) (c y : Point) :
    coshSq c ((mirror i).toEquiv y) =
      (9 * pairing c y + 7 * gap i c * gap i y)^2 / (81*(pairing c c * pairing y y)) := by
  let d := mv (mirrorMat i) (hom y.val) 3
  let r := (mirror i).toEquiv y
  have nz : d ≠ 0 := time_ne (mirrorSim i) y
  have rn : pairing r r = 81*pairing y y/(d*d) := by
    change 1-7*(act (mirrorSim i) y).val.dot (act (mirrorSim i) y).val = _
    rw [← form_hom,act_hom,form_scale,form_mv (mirrorSim i),form_hom]
    norm_num [pairing,d]
  change (pairing c r)^2/(pairing c c * pairing r r) = _
  have e : pairing c r = (9*pairing c y + 7*gap i c*gap i y)/d := mirror_pairing i c y
  rw [rn,e]
  field_simp [nz,(pairing_pos c c).ne',(pairing_pos y y).ne']

theorem coshSq_improves {i : Fin 6} {c y : Point}
    (near : 0 < gap i c) (far : gap i y < 0) :
    coshSq c ((mirror i).toEquiv y) < coshSq c y := by
  let n := 9*pairing c y + 7*gap i c*gap i y
  have rn : 0 < n := (div_pos_iff_of_pos_right (time_pos (mirrorSim i) y)).mp
    ((mirror_pairing i c y) ▸ pairing_pos c ((mirror i).toEquiv y))
  have less : n < 9*pairing c y := by
    dsimp [n]
    linarith only [mul_neg_of_pos_of_neg near far]
  have ss := mul_self_lt_mul_self rn.le less
  have denom : 0 < pairing c c * pairing y y := mul_pos (pairing_pos _ _) (pairing_pos _ _)
  rw [coshSq_mirror]
  change n^2 / (81*(pairing c c * pairing y y)) < (pairing c y)^2/(pairing c c * pairing y y)
  rw [← div_div]
  exact (div_lt_div_iff_of_pos_right denom).mpr ((div_lt_iff₀ (by norm_num : (0:ℝ)<81)).mpr
    (by nlinarith only [ss]))

noncomputable def nearestData : Data Point (Fin 6) where
  reflect := fun i => (mirror i).toEquiv
  invol := fun i => mirror_involutive i
  gap := gap
  score := coshSq
  on_wall := by
    intro i c y h
    simpa only [wallFix i c h] using (mirror i).metric c y
  improves := fun _ _ _ => coshSq_improves

#print axioms coshSq_mirror
#print axioms nearestData
end Census.FourCap
