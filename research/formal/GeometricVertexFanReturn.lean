import GeometricVertexFanDegree
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Function
variable {X : Tiling} {o y : Point}

def cmul (a b : P2) : P2 := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def code (u : Wedge.G) : P2 := ((u.1:ℝ),(u.2:ℝ))
private theorem code_mul (u v : Wedge.G) : code (Wedge.mul u v)=cmul (code u) (code v) := by
  ext <;> simp [Wedge.mul,code,cmul]
private theorem assoc (u v w : P2) : cmul (cmul u v) w=cmul u (cmul v w) := by ext <;> simp [cmul] <;> ring
private theorem scalar (c : ℝ) (u v : P2) : cmul (c • u) v=c • cmul u v := by ext <;> simp [cmul] <;> ring

noncomputable def shape (r u : Mark (X:=X) (o:=o) (y:=y)) : Fin 5 := (native_step r u).choose

theorem screen_next (ho : site X.val o) (r u : Mark (X:=X) (o:=o) (y:=y)) :
    ray r (orientedPerm ho u) 1=ray r u 2 := by
  rw [ray_column,ray_column]; congr 1
  change direction (successor u.val.val).x ((successor u.val.val).neighbor 1) = direction u.val.val.x (u.val.val.neighbor 2)
  rw [(successor_boundary _).1,(successor_boundary _).2.2]

private theorem sqpos (r u : Mark (X:=X) (o:=o) (y:=y)) : 0<dot2 (ray r u 1) (ray r u 1) := by
  have h := ray_increasing r u
  let a := ray r u 1
  by_contra! bad
  change a.1*a.1+a.2*a.2≤0 at bad
  have z1 : a.1=0 := by nlinarith only [bad,sq_nonneg a.1,sq_nonneg a.2]
  have z2 : a.2=0 := by nlinarith only [bad,sq_nonneg a.1,sq_nonneg a.2]
  change 0<a.1*(ray r u 2).2-a.2*(ray r u 2).1 at h
  simp [z1,z2] at h

theorem advances (ho : site X.val o) (r u : Mark (X:=X) (o:=o) (y:=y)) :
    ∃ b : ℝ, 0<b ∧ cmul (ray r u 1) (code (Wedge.step (shape r u)))=b • ray r (orientedPerm ho u) 1 := by
  let j := shape r u
  let a := ray r u 1; let c := ray r u 2
  obtain ⟨m,mp,re,im⟩ := (native_step r u).choose_spec
  change a.1*c.1+a.2*c.2=m*wedgeRe j at re
  change a.1*c.2-a.2*c.1=m*wedgeIm j at im
  refine ⟨dot2 a a/m,div_pos (sqpos r u) mp,?_⟩
  rw [screen_next]
  change cmul a (code (Wedge.step j))=(dot2 a a/m) • c
  apply Prod.ext
  · change a.1*wedgeRe j-a.2*wedgeIm j=(dot2 a a/m)*c.1
    unfold dot2; field_simp [mp.ne']; linear_combination -a.1*re+a.2*im
  · change a.1*wedgeIm j+a.2*wedgeRe j=(dot2 a a/m)*c.2
    unfold dot2; field_simp [mp.ne']; linear_combination -a.2*re-a.1*im

noncomputable def word (ho : site X.val o) (r : Mark (X:=X) (o:=o) (y:=y)) :
    Nat → Mark (X:=X) (o:=o) (y:=y) → List (Fin 5)
  | 0,_ => []
  | n+1,u => shape r u :: word ho r n (orientedPerm ho u)

theorem word_length (ho : site X.val o) (r u : Mark (X:=X) (o:=o) (y:=y)) (n : Nat) :
    (word ho r n u).length=n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [word,List.length_cons,ih]

theorem transport (ho : site X.val o) (r u : Mark (X:=X) (o:=o) (y:=y)) (n : Nat) :
    ∃ b : ℝ, 0<b ∧ cmul (ray r u 1) (code (Wedge.product (word ho r n u)))=
      b • ray r ((orientedPerm ho)^[n] u) 1 := by
  induction n generalizing u with
  | zero => exact ⟨1,zero_lt_one,by simp [word,Wedge.product,cmul,code]⟩
  | succ n ih =>
    obtain ⟨b,hb,s⟩ := advances ho r u
    obtain ⟨a,ha,t⟩ := ih (orientedPerm ho u)
    exact ⟨b*a,mul_pos hb ha,by rw [word,Wedge.product,code_mul,←assoc,s,scalar,t,smul_smul,Function.iterate_succ_apply]⟩

theorem returns (ho : site X.val o) (r u : Mark (X:=X) (o:=o) (y:=y)) {n : Nat}
    (returned : (orientedPerm ho)^[n] u=u) : Wedge.closed (Wedge.product (word ho r n u))=true := by
  let z := Wedge.product (word ho r n u)
  let s := ray r u 1
  obtain ⟨b,hb,eq⟩ := transport ho r u n
  rw [returned] at eq
  have x := congrArg Prod.fst eq; have y := congrArg Prod.snd eq
  change s.1*(z.1:ℝ)-s.2*(z.2:ℝ)=b*s.1 at x
  change s.1*(z.2:ℝ)+s.2*(z.1:ℝ)=b*s.2 at y
  have D : 0<s.1*s.1+s.2*s.2 := sqpos r u
  have real : (s.1*s.1+s.2*s.2)*((z.1:ℝ)-b)=0 := by linear_combination s.1*x+s.2*y
  have imag : (s.1*s.1+s.2*s.2)*(z.2:ℝ)=0 := by linear_combination -s.2*x+s.1*y
  have rp := (sub_eq_zero.mp ((mul_eq_zero.mp real).resolve_left D.ne'))
  have ip := (mul_eq_zero.mp imag).resolve_left D.ne'
  change decide (0<z.1 ∧ z.2=0)=true
  rw [decide_eq_true_eq]
  exact ⟨by exact_mod_cast (show 0<(z.1:ℝ) from rp.symm ▸ hb),by exact_mod_cast ip⟩

theorem physical_five (ho : site X.val o) (u : Mark (X:=X) (o:=o) (y:=y)) :
    let n := minimalPeriod (orientedPerm ho) u
    let w := word ho u n u
    0<n ∧ n≤9 ∧ Wedge.closed (Wedge.product w)=true ∧
      Wedge.pattern (w.count 0) (w.count 1) (w.count 2) (w.count 3) (w.count 4)=true := by
  classical
  letI := Fintype.ofEquiv (Fin 336) (flagNumbering X o ho).symm
  letI : Fintype (OrientedAt X o y) := Fintype.ofFinite _
  let n := minimalPeriod (orientedPerm ho) u
  have p : 0<n := minimalPeriod_pos_of_mem_periodicPts ((orientedPerm ho).injective.mem_periodicPts u)
  have deg := degree_le_nine u
  rw [Nat.card_eq_fintype_card] at deg
  have b : n≤9 := le_trans minimalPeriod_le_card deg
  have close := returns ho u u (isPeriodicPt_minimalPeriod (orientedPerm ho) u)
  have len := word_length ho u u n
  exact ⟨p,b,close,Wedge.five_fans (word ho u n u) (len.symm ▸ p) (len.symm ▸ (Nat.lt_succ_of_le b)) close⟩

#print axioms returns
#print axioms physical_five
end Census.Geometry.Recovery.SiteSphere.VertexFan
