import KleinDevelopment
import Projective
import Mathlib.Tactic.FinCases
namespace Census.Waterman
open Geometry Set

abbrev T (A : Type*) := A × A × A
abbrev H (A : Type*) := T A × A
def dot {A : Type*} [CommRing A] (a b : T A) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def pair {A : Type*} [CommRing A] (a b : H A) := a.2*b.2 - 7*dot a.1 b.1
def flip {A : Type*} [CommRing A] (u : T A) (a : H A) : H A :=
  let d := a.2 - dot u a.1
  ((a.1.1+d*u.1,a.1.2.1+d*u.2.1,a.1.2.2+d*u.2.2),a.2+7*d)

theorem flipDelta {A : Type*} [CommRing A] (u : T A) (hu : dot u u = 9) (a : H A) :
    (flip u a).2 - dot u (flip u a).1 = -(a.2-dot u a.1) := by
  let d := a.2-dot u a.1
  have e : dot u (flip u a).1 = dot u a.1 + d * dot u u := by simp [dot,flip,d]; ring
  rw [e,hu]; change a.2+7*d-(dot u a.1+d*9) = -d
  dsimp [d]; ring

theorem flip_flip {A : Type*} [CommRing A] (u : T A) (hu : dot u u = 9) (a : H A) :
    flip u (flip u a) = a := by
  let d := (flip u a).2-dot u (flip u a).1
  change (((flip u a).1.1+d*u.1,(flip u a).1.2.1+d*u.2.1,(flip u a).1.2.2+d*u.2.2),(flip u a).2+7*d) = a
  rw [show d = -(a.2-dot u a.1) from flipDelta u hu a]
  rcases a with ⟨⟨x,y,z⟩,t⟩
  simp [flip]; (repeat' apply And.intro) <;> ring

theorem flip_pair {A : Type*} [CommRing A] (u : T A) (hu : dot u u = 9) (a b : H A) :
    pair (flip u a) (flip u b) = pair a b := by
  have e : pair (flip u a) (flip u b) - pair a b =
      7*(a.2-dot u a.1)*(b.2-dot u b.1)*(9-dot u u) := by
    unfold pair flip dot; ring
  rw [hu,sub_self,mul_zero,sub_eq_zero] at e; exact e

def castT (v : T Int) : T ℝ := (v.1,v.2.1,v.2.2)
def castH (s : H Int) : H ℝ := (castT s.1,s.2)
theorem cast_dot (a b : T Int) : dot (castT a) (castT b) = ((dot a b : Int) : ℝ) := by simp [dot,castT]
theorem cast_pair (a b : H Int) : pair (castH a) (castH b) = ((pair a b : Int) : ℝ) := by simp [pair,castH,cast_dot]
theorem cast_flip (u : T Int) (a : H Int) : castH (flip u a) = flip (castT u) (castH a) := by simp [flip,castT,castH,dot]

theorem cauchy (a b : T ℝ) : (dot a b)^2 ≤ dot a a * dot b b := by
  unfold dot
  nlinarith only [sq_nonneg (a.1*b.2.1-a.2.1*b.1),sq_nonneg (a.1*b.2.2-a.2.2*b.1),
    sq_nonneg (a.2.1*b.2.2-a.2.2*b.2.1)]

theorem nn (a : T ℝ) : 0 ≤ dot a a := by
  unfold dot; nlinarith only [sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]

theorem positiveTime (u : T ℝ) (hu : dot u u = 9) (s : H ℝ) (ht : 0 < s.2)
    (hn : 0 < pair s s) : 0 < (flip u s).2 := by
  have e := cauchy u s.1
  rw [hu] at e
  change 0 < s.2+7*(s.2-dot u s.1)
  change 0 < s.2*s.2-7*dot s.1 s.1 at hn
  by_contra! hh
  have h : 8*s.2 ≤ 7*dot u s.1 := by linarith
  have m := mul_self_le_mul_self (by linarith : 0 ≤ 8*s.2) h
  nlinarith only [m,hn,e,sq_nonneg s.2]

abbrev Dir := {u : T Int // dot u u = 9}
def Site := {s : H Int // pair s s = 1 ∧ 0 < s.2 ∧ s.2 % 7 = 1}
def root : Site := ⟨((0,0,0),1),by decide⟩
def step (u : Dir) (s : Site) : Site :=
  ⟨flip u.val s.val,by
    refine ⟨(flip_pair _ u.property _ _).trans s.property.1,?_,?_⟩
    · have z := positiveTime (castT u.val) (by rw [cast_dot,u.property]; norm_num) (castH s.val)
        (by change 0 < (s.val.2 : ℝ); exact_mod_cast s.property.2.1) (by rw [cast_pair,s.property.1]; norm_num)
      rw [← cast_flip] at z
      change 0 < ((flip u.val s.val).2 : ℝ) at z
      exact_mod_cast z
    · change (s.val.2+7*_)%7=1
      simpa using s.property.2.2⟩

@[simp] theorem step_step (u : Dir) (z : Site) : step u (step u z) = z :=
  Subtype.ext (flip_flip _ u.property z.val)

def liftPoint (x : Point) : H ℝ := (flat x,1)
theorem lift_pos (x : Point) : 0 < pair (liftPoint x) (liftPoint x) := by
  change 0 < 1*1-7*x.val.dot x.val; linarith [x.property]

noncomputable def project (a : H ℝ) (ha : 0 < pair a a) : Point :=
  ⟨⟨a.1.1/a.2,a.1.2.1/a.2,a.1.2.2/a.2⟩,by
    have nz : a.2 ≠ 0 := fun e => by
      unfold pair at ha; rw [e] at ha; linarith [nn a.1]
    change 7*(_/_*(_/_)+_/_*(_/_)+_/_*(_/_)) < 1
    rw [show 7*(a.1.1/a.2*(a.1.1/a.2)+a.1.2.1/a.2*(a.1.2.1/a.2)+a.1.2.2/a.2*(a.1.2.2/a.2)) = 7*dot a.1 a.1/a.2^2 by unfold dot; ring,div_lt_one (sq_pos_of_ne_zero nz)]
    unfold pair at ha; nlinarith only [ha]⟩

noncomputable def scaled (a : H ℝ) (k : ℝ) : H ℝ := ((a.1.1*k,a.1.2.1*k,a.1.2.2*k),a.2*k)
theorem projLift (a : H ℝ) (ha : 0 < pair a a) (pos : 0 < a.2) :
    liftPoint (project a ha) = scaled a (1/a.2) := by
  apply Prod.ext
  · simp [liftPoint,flat,xyz,project,scaled,div_eq_mul_inv]
  · change 1 = a.2 * (1/a.2); field_simp

theorem scaled_flip (u : T ℝ) (a : H ℝ) (k : ℝ) : flip u (scaled a k) = scaled (flip u a) k := by
  simp [flip,scaled,dot]; (repeat' apply And.intro) <;> ring

theorem scaled_pair (a b : H ℝ) (k l : ℝ) :
    pair (scaled a k) (scaled b l) = k*l*pair a b := by
  simp [scaled,pair,dot]; ring

def normDir (u : Dir) : dot (castT u.val) (castT u.val) = 9 := by rw [cast_dot,u.property]; norm_num
noncomputable def changeFrame (u : Dir) (x : Point) : Point :=
  project (flip (castT u.val) (liftPoint x)) (by rw [flip_pair _ (normDir u)]; exact lift_pos _)
noncomputable def scaleAt (u : Dir) (x : Point) := 1 / (flip (castT u.val) (liftPoint x)).2
theorem scale_pos (u : Dir) (x : Point) : 0 < scaleAt u x :=
  one_div_pos.mpr (positiveTime _ (normDir u) _ (by exact zero_lt_one) (lift_pos x))
theorem changed (u : Dir) (x : Point) : liftPoint (changeFrame u x) =
    scaled (flip (castT u.val) (liftPoint x)) (scaleAt u x) := by
  apply projLift
  exact positiveTime _ (normDir u) _ (by exact zero_lt_one) (lift_pos x)

theorem same_lift (a b : Point) (k : ℝ) (e : liftPoint a = scaled (liftPoint b) k) : a = b := by
  have k1 := congrArg Prod.snd e
  change 1 = 1*k at k1
  rw [one_mul] at k1
  subst k
  apply flat_inj
  simpa [liftPoint,scaled] using congrArg Prod.fst e

@[simp] theorem change_twice (u : Dir) (x : Point) : changeFrame u (changeFrame u x) = x := by
  apply same_lift _ _ (scaleAt u x*scaleAt u (changeFrame u x))
  rw [changed,changed,scaled_flip,flip_flip _ (normDir u)]
  simp [scaled]; (repeat' apply And.intro) <;> ring

theorem cformula (a b : Point) : coshSq a b =
    pair (liftPoint a) (liftPoint b)^2 / (pair (liftPoint a) (liftPoint a)*pair (liftPoint b) (liftPoint b)) := by
  simp [coshSq,liftPoint,pair,dot,flat,xyz,V.dot]

noncomputable def reflection (u : Dir) : Motion where
  toEquiv := ⟨changeFrame u,changeFrame u,change_twice u,change_twice u⟩
  metric a b := by
    change coshSq (changeFrame u a) (changeFrame u b) = coshSq a b
    rw [cformula,cformula,changed,changed]
    simp only [scaled_pair,flip_pair _ (normDir u)]
    field_simp [(scale_pos u a).ne',(scale_pos u b).ne',(lift_pos a).ne',(lift_pos b).ne']

noncomputable def cost (p : Point) (s : Site) := pair (liftPoint p) (castH s.val)
@[simp] theorem cost_root (p : Point) : cost p root = 1 := by simp [cost,root,castH,castT,liftPoint,pair,dot]
theorem cost_step (u : Dir) (p : Point) (s : Site) :
    cost (changeFrame u p) (step u s) = scaleAt u p * cost p s := by
  unfold cost
  rw [changed,show castH (step u s).val = flip (castT u.val) (castH s.val) from cast_flip _ _]
  have id (b : H ℝ) : b = scaled b 1 := by simp [scaled]
  conv_lhs => rhs; rw [id (flip _ _)]
  rw [scaled_pair,flip_pair _ (normDir u),mul_one]

def Adj (s t : Site) := pair s.val t.val = 8
theorem adjRoot (u : Dir) : Adj root (step u root) := by simp [Adj,pair,root,step,flip,dot]
@[simp] theorem adj_step (u : Dir) (s t : Site) : Adj (step u s) (step u t) ↔ Adj s t := by
  unfold Adj step; rw [flip_pair _ u.property]

#print axioms reflection
#print axioms cost_step
end Census.Waterman
