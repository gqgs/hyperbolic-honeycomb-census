import AmbientCompact
import Mathlib.Tactic.FinCases

namespace Census.Projective
open Geometry
abbrev R4 := Fin 4 → ℝ
abbrev M4 := Fin 4 → Fin 4 → Int
def four {α : Type*} (a b c d : α) (i : Fin 4) :=
  if i=0 then a else if i=1 then b else if i=2 then c else d
def weight (i : Fin 4) : Int := if i=3 then 1 else -7
def hom (p : V) : R4 := four p.x p.y p.z 1
noncomputable def mv (A : M4) (x : R4) (i : Fin 4) : ℝ := ∑ j, (A i j : ℝ)*x j
noncomputable def form (x y : R4) : ℝ := ∑ i, (weight i : ℝ)*x i*y i
noncomputable def linear (l x : R4) : ℝ := ∑ i, l i * x i
noncomputable def pull (A : M4) (l : R4) (j : Fin 4) : ℝ := ∑ i, l i*(A i j : ℝ)
def gram (A : M4) (i j : Fin 4) := ∑ k, weight k * A k i * A k j
def prod (B A : M4) (i j : Fin 4) := ∑ k, B i k * A k j

theorem linear_mv (A : M4) (l x : R4) : linear l (mv A x) = linear (pull A l) x := by
  unfold linear mv pull
  simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem form_hom (a b : V) : form (hom a) (hom b) = 1-7*a.dot b := by
  simp [form,hom,weight,four,Fin.sum_univ_four,V.dot]
  ring

theorem form_scale (a b : R4) (s t : ℝ) :
    form (fun i => a i / s) (fun i => b i / t) = form a b / (s*t) := by
  unfold form
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _; rw [mul_inv_rev]; ring

theorem linear_scale (l a : R4) (s : ℝ) :
    linear l (fun i => a i/s) = linear l a / s := by
  unfold linear; simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _; ring

structure Sim (A : M4) (m : Int) : Prop where
  pos : 0 < m
  columns : ∀ i j, gram A i j = if i=j then m*weight i else 0
  future : 0 < A 3 3

theorem form_mv {A m} (s : Sim A m) (x y : R4) :
    form (mv A x) (mv A y) = (m : ℝ)*form x y := by
  have recur : form (mv A x) (mv A y) =
      ∑ i, ∑ j, ∑ k, (weight k : ℝ) * (A k j : ℝ) * (A k i : ℝ) * x j * y i := by
    unfold form mv
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    -- Swap the original row index past both column indices.
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [recur]
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← Finset.sum_mul]
  have c (j : Fin 4) : ∑ k, (weight k : ℝ) * (A k j : ℝ) * (A k i : ℝ) =
      if j=i then (m : ℝ)*(weight j : ℝ) else 0 := by
    split <;> rename_i eq <;> simpa [gram,eq] using congrArg (fun z : Int => (z : ℝ)) (s.columns j i)
  simp_rw [c]
  simp [ite_mul,mul_assoc]

theorem compose_mv {A B : M4} {m : Int} (eq : ∀ i j, prod B A i j = if i=j then m else 0)
    (x : R4) (i : Fin 4) : mv B (mv A x) i = (m : ℝ)*x i := by
  unfold mv
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have c (j : Fin 4) : ∑ k, (B i k : ℝ)*(A k j : ℝ) = if i=j then (m:ℝ) else 0 := by
    split <;> rename_i e <;> simpa [prod,e] using congrArg (fun z : Int => (z : ℝ)) (eq i j)
  simp_rw [c]; simp [ite_mul]

theorem time_ne {A m} (s : Sim A m) (p : Point) : mv A (hom p.val) 3 ≠ 0 := by
  let z := mv A (hom p.val)
  have pos : 0 < form z z := by
    rw [form_mv s,form_hom]
    exact mul_pos (by exact_mod_cast s.pos) (sub_pos.mpr p.property)
  change z 3 ≠ 0
  intro eq
  simp [form,weight,Fin.sum_univ_four,eq] at pos
  nlinarith only [pos,sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]

def interp (p : Point) (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) : Point :=
  ⟨⟨t*p.val.x,t*p.val.y,t*p.val.z⟩,by
    have nn : 0 ≤ p.val.dot p.val := by unfold V.dot; nlinarith [sq_nonneg p.val.x,sq_nonneg p.val.y,sq_nonneg p.val.z]
    have bound := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr h1)) nn
    have bound' := mul_nonneg (sub_nonneg.mpr h1) nn
    have inside := p.property
    unfold V.dot at *
    nlinarith only [bound,bound',inside]⟩

theorem time_pos {A m} (s : Sim A m) (p : Point) : 0 < mv A (hom p.val) 3 := by
  let a : ℝ := A 3 3
  let b := mv A (hom p.val) 3
  have ha : 0 < a := by dsimp [a]; exact_mod_cast s.future
  by_contra! neg
  change b ≤ 0 at neg
  let t := a/(a-b)
  have delta : 0 < a-b := by linarith
  have ht : 0 ≤ t := (div_pos ha delta).le
  have h1 : t ≤ 1 := (div_le_one delta).mpr (by linarith)
  have nz := time_ne s (interp p t ht h1)
  have e : mv A (hom (interp p t ht h1).val) 3 = t*b + (1-t)*a := by
    simp [interp,b,a,mv,hom,four,Fin.sum_univ_four]; ring
  apply nz
  rw [e]
  dsimp [t]; field_simp [ne_of_gt delta]; ring

noncomputable def affine (z : R4) : V := ⟨z 0/z 3,z 1/z 3,z 2/z 3⟩
theorem hom_affine (z : R4) (nz : z 3 ≠ 0) : hom (affine z) = fun i => z i/z 3 := by
  funext i; fin_cases i <;> simp [hom,affine,four,nz]

noncomputable def act {A m} (s : Sim A m) (p : Point) : Point :=
  ⟨affine (mv A (hom p.val)),by
    let z := mv A (hom p.val)
    have hz := time_ne s p
    apply sub_pos.mp
    rw [← form_hom,hom_affine _ hz,form_scale,form_mv s,form_hom]
    exact div_pos (mul_pos (by exact_mod_cast s.pos) (sub_pos.mpr p.property))
      (mul_self_pos.mpr hz)⟩

theorem act_hom {A m} (s : Sim A m) (p : Point) :
    hom (act s p).val = fun i => mv A (hom p.val) i / mv A (hom p.val) 3 :=
  hom_affine _ (time_ne s p)

theorem act_metric {A m} (s : Sim A m) (p q : Point) :
    coshSq (act s p) (act s q) = coshSq p q := by
  unfold coshSq
  simp only [← form_hom,act_hom,form_scale,form_mv s]
  have hp := time_ne s p
  have hq := time_ne s q
  have hm : (m:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast s.pos)
  have pu : form (hom p.val) (hom p.val) ≠ 0 := by rw [form_hom]; exact ne_of_gt (sub_pos.mpr p.property)
  have qu : form (hom q.val) (hom q.val) ≠ 0 := by rw [form_hom]; exact ne_of_gt (sub_pos.mpr q.property)
  field_simp [hp,hq,hm,pu,qu]

theorem act_cancel {A B m n l} (s : Sim A m) (t : Sim B n) (hl : l ≠ 0)
    (e : ∀ i j, prod B A i j = if i=j then l else 0) (p : Point) :
    act t (act s p) = p := by
  have z := time_ne s p
  have nz : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  have v (i : Fin 4) : mv B (hom (act s p).val) i =
      (l : ℝ)*hom p.val i / mv A (hom p.val) 3 := by
    rw [act_hom,← compose_mv e]
    unfold mv
    simp only [div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  apply Subtype.ext
  change affine (mv B (hom (act s p).val)) = p.val
  unfold affine
  rw [v 0,v 1,v 2,v 3]
  let d := mv A (hom p.val) 3
  have clear (b : ℝ) : ((l:ℝ)*b/d) / ((l:ℝ)*1/d) = b := by
    dsimp [d]; field_simp [z,nz]
  change V.mk ((_ * p.val.x / d) / ((l:ℝ)*1/d))
    ((_ * p.val.y / d) / ((l:ℝ)*1/d)) ((_ * p.val.z / d) / ((l:ℝ)*1/d)) = _
  simp only [clear]


structure Placement where
  forward : M4
  backward : M4
  factor : Int
  inverseFactor : Int
  product : Int
structure Placement.Valid (P : Placement) : Prop where
  forwardSim : Sim P.forward P.factor
  backwardSim : Sim P.backward P.inverseFactor
  nonzero : P.product ≠ 0
  left : ∀ i j, prod P.backward P.forward i j = if i=j then P.product else 0
  right : ∀ i j, prod P.forward P.backward i j = if i=j then P.product else 0

noncomputable def Placement.motion {P : Placement} (v : P.Valid) : Motion :=
  ⟨⟨act v.forwardSim,act v.backwardSim,act_cancel _ _ v.nonzero v.left,
    act_cancel _ _ v.nonzero v.right⟩,act_metric v.forwardSim⟩

#print axioms Placement.motion
end Census.Projective
