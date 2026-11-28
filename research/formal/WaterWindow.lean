import WaterLattice
namespace Census.Waterman
open Geometry Set

def Window (x : T ℝ) := ∀ u : Dir, dot (castT u.val) x ≤ 1

private theorem radial (x a b c : T ℝ) (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (total : p+q+r ≤ 1) (ha : dot a a ≤ 5/36) (hb : dot b b ≤ 5/36) (hc : dot c c ≤ 5/36)
    (mix : dot x x = p*dot x a+q*dot x b+r*dot x c) : dot x x ≤ 5/36 := by
  by_contra! big
  have lower (y : T ℝ) (h : dot y y ≤ 5/36) : dot x y < dot x x := by
    by_contra! d
    have sq := mul_self_le_mul_self (nn x) d
    have neg := mul_lt_mul_of_pos_left (lt_of_le_of_lt h big) (lt_trans (by norm_num : 0 < (5/36:ℝ)) big)
    nlinarith only [sq,neg,cauchy x y]
  let m := max 0 (max (dot x a) (max (dot x b) (dot x c)))
  have bound : m < dot x x := max_lt (by linarith) (max_lt (lower _ ha) (max_lt (lower _ hb) (lower _ hc)))
  have A : dot x a ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have B : dot x b ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have C : dot x c ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have t := mul_le_mul_of_nonneg_right total (show 0 ≤ m from le_max_left _ _)
  linarith only [mix,bound,t,mul_le_mul_of_nonneg_left A hp,mul_le_mul_of_nonneg_left B hq,
    mul_le_mul_of_nonneg_left C hr]

theorem sorted_bound (a b c : ℝ) (ab : b ≤ a) (bc : c ≤ b) (zc : 0 ≤ c)
    (ha : 3*a ≤ 1) (hb : 2*a+2*b+c ≤ 1) : a*a+b*b+c*c ≤ 5/36 := by
  let A : T ℝ := (1/3,0,0)
  let B : T ℝ := (1/3,1/6,0)
  let C : T ℝ := (1/3,1/9,1/9)
  let D : T ℝ := (1/4,1/4,0)
  let E : T ℝ := (1/5,1/5,1/5)
  by_cases h : b+b+c ≤ a
  · apply radial (a,b,c) A B C (3*(a-2*b-c)) (6*(b-c)) (9*c) <;>
      first | linarith | (norm_num [dot,A,B,C] <;> ring)
  · by_cases h' : a-b ≤ b-c
    · apply radial (a,b,c) B D E (6*(a-b)) (4*(2*b-c-a)) (5*c) <;>
        first | linarith | (norm_num [dot,B,D,E] <;> ring)
    · apply radial (a,b,c) B C E (6*(b-c)) (9*((a-2*b+c)/2)) (5*(c-(a-2*b+c)/2)) <;>
        first | linarith | (norm_num [dot,B,C,E] <;> ring)

noncomputable def sgn (x : ℝ) (i : Int) : Int := if x < 0 then -i else i
theorem weightedAbs (x : ℝ) (i : Int) : (sgn x i : ℝ)*x = i*|x| := by
  by_cases h : x<0
  · simp [sgn,h,abs_of_neg h]
  · simp [sgn,h,abs_of_nonneg (not_lt.mp h)]
theorem signSq (x : ℝ) (i : Int) : sgn x i * sgn x i = i*i := by
  unfold sgn; split <;> simp

theorem window_bound (x : T ℝ) (hw : Window x) : dot x x ≤ 5/36 := by
  rcases x with ⟨x,y,z⟩
  have side (i j k : Int) (h : i*i+j*j+k*k=9) : i*|x|+j*|y|+k*|z| ≤ 1 := by
    let u : Dir := ⟨(sgn x i,sgn y j,sgn z k),by simpa [dot,signSq] using h⟩
    simpa [u,dot,castT,weightedAbs] using hw u
  have A := side 3 0 0 (by decide)
  have B := side 0 3 0 (by decide)
  have C := side 0 0 3 (by decide)
  have D := side 2 2 1 (by decide)
  have E := side 2 1 2 (by decide)
  have F := side 1 2 2 (by decide)
  norm_num at A B C D E F
  have sorted (a b c : ℝ) (H : c ≤ b ∧ b ≤ a) (hz : 0 ≤ c) (s : 3*a ≤ 1)
      (t : 2*a+2*b+c ≤ 1) := sorted_bound a b c H.2 H.1 hz s t
  unfold dot
  simp only [← sq_abs x, ← sq_abs y, ← sq_abs z,← pow_two] 
  rcases le_total |x| |y| with h | h
  · rcases le_total |y| |z| with i | i
    · nlinarith only [sorted _ _ _ ⟨h,i⟩ (abs_nonneg x) C (by linarith only [F])]
    · rcases le_total |x| |z| with j | j
      · nlinarith only [sorted _ _ _ ⟨j,i⟩ (abs_nonneg x) B (by linarith only [F])]
      · nlinarith only [sorted _ _ _ ⟨j,h⟩ (abs_nonneg z) B (by linarith only [D])]
  · rcases le_total |x| |z| with i | i
    · nlinarith only [sorted _ _ _ ⟨h,i⟩ (abs_nonneg y) C (by linarith only [E])]
    · rcases le_total |y| |z| with j | j
      · nlinarith only [sorted _ _ _ ⟨j,i⟩ (abs_nonneg y) A (by linarith only [E])]
      · nlinarith only [sorted _ _ _ ⟨j,h⟩ (abs_nonneg z) A (by linarith only [D])]

theorem root_of_time {s : Site} (h : s.val.2 < 8) : s = root := by
  have ht := s.property.2.1
  have mod7 := s.property.2.2
  have t : s.val.2 = 1 := by omega
  have norm := s.property.1
  unfold pair dot at norm
  rw [t] at norm
  have zero (x y z : Int) (e : 1*1-7*(x*x+y*y+z*z)=1) : x=0 ∧ y=0 ∧ z=0 := by
    have sx := sq_nonneg x
    have sy := sq_nonneg y
    have sz := sq_nonneg z
    (repeat' apply And.intro) <;> apply mul_self_eq_zero.mp <;> nlinarith
  obtain ⟨a,b,c⟩ := zero _ _ _ norm
  exact Subtype.ext (Prod.ext (Prod.ext a (Prod.ext b c)) t)

theorem descending {s : Site} (ne : s ≠ root) : ∃ u : Dir, (step u s).val.2 < s.val.2 := by
  by_contra! bad
  let t : ℝ := s.val.2
  have tp : 0<t := by dsimp [t]; exact_mod_cast s.property.2.1
  let a := castT s.val.1
  let x : T ℝ := (a.1/t,a.2.1/t,a.2.2/t)
  have hw : Window x := by
    intro u
    have z := bad u
    change s.val.2 ≤ s.val.2+7*(s.val.2-dot u.val s.val.1) at z
    have le : dot u.val s.val.1 ≤ s.val.2 := by omega
    have b : dot (castT u.val) a ≤ t := by rw [show a = castT s.val.1 from rfl,cast_dot]; dsimp [t]; exact_mod_cast le
    have eq : dot (castT u.val) x = dot (castT u.val) a /t := by unfold x dot; ring
    rw [eq,div_le_one tp]; exact b
  have e : dot x x = dot a a /(t*t) := by unfold x dot; ring
  have hn : t*t-7*dot a a = 1 := by
    change pair (castH s.val) (castH s.val) = 1
    rw [cast_pair,s.property.1]; norm_num
  have bound := window_bound x hw
  rw [e,div_le_iff₀ (mul_pos tp tp)] at bound
  have sm : t < 8 := by nlinarith [sq_nonneg (t-8)]
  dsimp [t] at sm
  exact ne (root_of_time (by exact_mod_cast sm))
#print axioms descending
end Census.Waterman
