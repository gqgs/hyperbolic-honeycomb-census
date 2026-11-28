import ChamberNearestFourCap

namespace Census.FourCap
open Geometry Projective

/-- An equidistant center lies on the reflecting wall whenever the two
sites differ by reflection and the initial site is off that wall. -/
theorem mirror_bisector {i : Fin 6} {x y : Point} (hy : gap i y ≠ 0)
    (h : coshSq x y = coshSq x ((mirror i).toEquiv y)) : gap i x = 0 := by
  let n := 9*pairing x y + 7*gap i x*gap i y
  let d := pairing x x * pairing y y
  have dp : 0 < d := mul_pos (pairing_pos x x) (pairing_pos y y)
  have np : 0 < n := (div_pos_iff_of_pos_right (time_pos (mirrorSim i) y)).mp
    ((mirror_pairing i x y) ▸ pairing_pos x ((mirror i).toEquiv y))
  rw [coshSq_mirror] at h
  change (pairing x y)^2/d = n^2/(81*d) at h
  rw [← div_div (n^2) 81 d,div_left_inj' dp.ne'] at h
  have sq : (9*pairing x y)^2 = n^2 := by linarith only [(eq_div_iff (by norm_num : (81:ℝ) ≠ 0)).mp h]
  have eq := (sq_eq_sq₀ (mul_nonneg (by norm_num) (pairing_pos x y).le) np.le).mp sq
  have zero : gap i x * gap i y = 0 := by dsimp [n] at eq; linarith
  exact (mul_eq_zero.mp zero).resolve_right hy

theorem mirror_bisector_fix (i : Fin 6) (x : Point) (hi : i.val < 3)
    (h : coshSq x origin = coshSq x ((mirror i).toEquiv origin)) : (mirror i).toEquiv x = x := by
  apply wallFix i x (mirror_bisector ?_ h)
  have active : ∀ j : Fin 6, j.val < 3 → row j 3 ≠ 0 := by decide +kernel
  have nz : (row i 3 : ℝ) ≠ 0 := by exact_mod_cast active i hi
  simpa only [gap,gapV_coordinates,origin,mul_zero,zero_add] using nz

#print axioms mirror_bisector_fix
end Census.FourCap
