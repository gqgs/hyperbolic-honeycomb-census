import GeometricVertexFanOrbit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Function Real
variable {X : Tiling} {o y : Point}

def gaussian (a : Wedge.G) : ℂ := ⟨a.1,a.2⟩
noncomputable def width (j : Fin 5) := (gaussian (Wedge.step j)).arg

private theorem op (u v : Wedge.G) : gaussian (Wedge.mul u v)=gaussian u*gaussian v := by
  apply Complex.ext <;> simp [gaussian,Wedge.mul]
private theorem signs (j : Fin 5) : 0<(gaussian (Wedge.step j)).re ∧ 0<(gaussian (Wedge.step j)).im := by
  have z : ∀ i : Fin 5, 0<wedgeRe i ∧ 0<wedgeIm i := by decide +kernel
  change 0<(wedgeRe j:ℝ) ∧ 0<(wedgeIm j:ℝ)
  exact ⟨by exact_mod_cast (z j).1,by exact_mod_cast (z j).2⟩

theorem width_range (j : Fin 5) : 0<width j ∧ width j<π/2 := by
  obtain ⟨r,i⟩ := signs j
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr i.le) (fun eq => i.ne' (Complex.arg_eq_zero_iff.mp eq.symm).2),Complex.arg_lt_pi_div_two_iff.mpr (Or.inl r)⟩

theorem width_is_geometric (r u : Mark (X:=X) (o:=o) (y:=y)) :
    (⟨dot2 (ray r u 1) (ray r u 2),det2 (ray r u 1) (ray r u 2)⟩ : ℂ).arg=width (shape r u) := by
  obtain ⟨m,h,real,imag⟩ := (native_step r u).choose_spec
  have id : (⟨dot2 (ray r u 1) (ray r u 2),det2 (ray r u 1) (ray r u 2)⟩ : ℂ)=
      (m:ℂ)*gaussian (Wedge.step (shape r u)) := by
    apply Complex.ext
    · simpa [gaussian,Wedge.step,shape] using real
    · simpa [gaussian,Wedge.step,shape] using imag
  rw [id,Complex.arg_real_mul _ h]; rfl

/-- The angle read by the gallery is the ordinary Euclidean angle of the
two projected rays on the round sphere, expressed by its dot product and
oriented area in the perpendicular plane. -/
theorem round_width (r u : Mark (X:=X) (o:=o) (y:=y)) :
    let a := column u 0
    let p := projectTangent a (column u 1); let q := projectTangent a (column u 2)
    (⟨dot p q,triple a p q/3⟩ : ℂ).arg=width (shape r u) := by
  let a := column u 0; let b := column r 1
  let x := column u 1; let z := column u 2
  let D := 81-dot a b^2
  have pos : 0<D := by change 0<81-dot (column u 0) _^2; rw [common_tip r u]; exact referenceD r
  have c := chart_forms a b x z (xyz_norm _ _) (xyz_norm _ _)
  have e (j : Fin 3) : ray r u j=chart a b (column u j) := by rw [ray_column,←common_tip r u]
  have dr : dot (projectTangent a x) (projectTangent a z)=9*(9*dot x z-dot a x*dot a z) := by
    have eq : dot (projectTangent a x) (projectTangent a z)=81*dot x z+(dot a a-18)*dot a x*dot a z := by simp [dot,projectTangent]; ring
    rw [eq,show dot a a=9 from xyz_norm _ _]; ring
  have tr : triple a (projectTangent a x) (projectTangent a z)=81*triple a x z := by
    simp [triple,cross,dot,projectTangent]; ring
  let h : ℂ := ⟨dot2 (ray r u 1) (ray r u 2),det2 (ray r u 1) (ray r u 2)⟩
  have m : (⟨dot (projectTangent a x) (projectTangent a z),triple a (projectTangent a x) (projectTangent a z)/3⟩ : ℂ)=
      ((9/D:ℝ):ℂ)*h := by
    apply Complex.ext
    · change _=(9/D)*h.re-0*h.im
      rw [dr,zero_mul,sub_zero]
      change _=(9/D)*dot2 (ray r u 1) (ray r u 2)
      rw [e,e,c.1]; change _=(9/D)*(D*_); field_simp [pos.ne']
    · change _=(9/D)*h.im+0*h.re
      rw [tr,zero_mul,add_zero]
      change _=(9/D)*det2 (ray r u 1) (ray r u 2)
      rw [e,e,c.2]; change _=(9/D)*(D*_); field_simp [pos.ne']; ring
  dsimp only
  rw [m,Complex.arg_real_mul _ (div_pos (by norm_num) pos)]
  exact width_is_geometric r u

private theorem arg_sum (w : List (Fin 5)) : gaussian (Wedge.product w)≠0 ∧
    ((gaussian (Wedge.product w)).arg : Real.Angle)=((w.map width).sum:ℝ) := by
  induction w with
  | nil =>
    have e : gaussian (Wedge.product [])=1 := by apply Complex.ext <;> norm_num [gaussian,Wedge.product]
    simp [e]
  | cons j t ih =>
    have nz : gaussian (Wedge.step j)≠0 := fun e => (signs j).1.ne' (congrArg Complex.re e)
    rw [Wedge.product,op]
    refine ⟨mul_ne_zero nz ih.1,?_⟩
    rw [Complex.arg_mul_coe_angle nz ih.1,ih.2]
    simp only [List.map_cons,List.sum_cons,Real.Angle.coe_add,width]

private theorem magnitude (w : List (Fin 5)) : 0≤(w.map width).sum ∧
    (w.map width).sum≤w.length*(π/2) ∧ (w≠[] → (w.map width).sum<w.length*(π/2)) := by
  induction w with
  | nil => simp
  | cons j t h =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    obtain ⟨pos,lt⟩ := width_range j
    refine ⟨add_nonneg pos.le h.1,?_,fun _ => ?_⟩ <;> linarith only [lt,h.2.1]

private theorem single_turn (w : List (Fin 5)) (h : Wedge.closed (Wedge.product w)=true)
    (size : w.length≤8) (non : 0<w.length) : (w.map width).sum=2*π := by
  have k := arg_sum w
  have p : 0<(Wedge.product w).1 ∧ (Wedge.product w).2=0 := of_decide_eq_true h
  have arg : (gaussian (Wedge.product w)).arg=0 := Complex.arg_eq_zero_iff.mpr
    ⟨by change 0≤((Wedge.product w).1:ℝ); exact_mod_cast p.1.le,by change ((Wedge.product w).2:ℝ)=0; exact_mod_cast p.2⟩
  have zero : (((w.map width).sum:ℝ):Real.Angle)=0 := k.2.symm.trans (by rw [arg]; rfl)
  obtain ⟨n,eq⟩ := Real.Angle.coe_eq_zero_iff.mp zero
  rw [zsmul_eq_mul] at eq
  have pi := Real.pi_pos
  have plus : 0<(w.map width).sum := by
    cases w with
    | nil => simp at non
    | cons j t => exact add_pos_of_pos_of_nonneg (width_range j).1 (magnitude t).1
  have npos : (0:ℝ)<n := pos_of_mul_pos_left (eq.symm ▸ plus) (by positivity)
  have bound := (magnitude w).2.2 (fun e => by simp [e] at non)
  have sz : (w.length:ℝ)≤8 := by exact_mod_cast size
  have limit : (w.map width).sum<4*π := by linarith only [bound,mul_le_mul_of_nonneg_right sz (show 0≤π/2 by positivity)]
  have nlt : (n:ℝ)<2 := by
    apply lt_of_mul_lt_mul_right (a:=2*π)
    · rw [eq]; linarith only [limit]
    · positivity
  have ia : (0:Int)<n := by exact_mod_cast npos
  have ib : n<(2:Int) := by exact_mod_cast nlt
  have ni : n=1 := by omega
  rw [ni] at eq
  simpa using eq.symm

theorem one_turn (ho : site X.val o) (u : Mark (X:=X) (o:=o) (y:=y)) :
    let w := word ho u (minimalPeriod (orientedPerm ho) u) u
    (w.map width).sum=2*π := by
  let n := minimalPeriod (orientedPerm ho) u
  let w := word ho u n u
  obtain ⟨pos,_,close,patt⟩ := physical_five ho u
  change Wedge.pattern (w.count 0) (w.count 1) (w.count 2) (w.count 3) (w.count 4)=true at patt
  have ns : ∀ v : List (Fin 5), v.count 0+v.count 1+v.count 2+v.count 3+v.count 4=v.length := by
    intro v; induction v with
    | nil => rfl
    | cons j _ h => fin_cases j <;> simp [Fin.ext_iff] <;> omega
  have len : w.length=n := word_length ho u u n
  apply single_turn w close _ (len.symm ▸ pos)
  have e := ns w
  simp [Wedge.pattern] at patt
  rcases patt with h|h|h|h|h <;> omega

#print axioms width_is_geometric
#print axioms round_width
#print axioms one_turn
end Census.Geometry.Recovery.SiteSphere.VertexFan
