import Projective
import ResidueFan

/-! Certificates for finite tables of integral projective reflections. The lift
records a positive homogeneous scale and therefore also transports inequalities. -/
namespace Census.ResidueFan
open Projective Geometry Set

/-- The integer matrix induces the indicated permutation of the Klein ball. -/
def Lifts (M : M4) (g : Equiv.Perm Point) : Prop :=
  ∀ x : Point, ∃ t : ℝ, 0 < t ∧ ∀ j, mv M (hom x.val) j = t * hom (g x).val j

theorem lifts_act {M : M4} {m : Int} (s : Sim M m) {g : Equiv.Perm Point}
    (realizes : ∀ x, g x = act s x) : Lifts M g := by
  intro x
  refine ⟨_,time_pos s x,?_⟩
  intro j
  rw [realizes,act_hom]
  field_simp [time_ne s x]

theorem lifts_id {M : M4} {d : Int} (pos : 0 < d)
    (entries : ∀ i j, M i j = if i = j then d else 0) : Lifts M 1 := by
  intro x
  refine ⟨d,by exact_mod_cast pos,?_⟩
  intro j
  classical
  simp [mv,entries,apply_ite,ite_mul]

theorem lifts_unique {M : M4} {g h : Equiv.Perm Point} (a : Lifts M g)
    (b : Lifts M h) : g = h := by
  apply Equiv.ext; intro x
  obtain ⟨s,hs,ha⟩ := a x
  obtain ⟨t,_,hb⟩ := b x
  have st := (ha 3).symm.trans (hb 3)
  change s * 1 = t * 1 at st
  simp only [mul_one] at st
  subst t
  have eq (j : Fin 4) := mul_left_cancel₀ hs.ne' ((ha j).symm.trans (hb j))
  apply flat_inj
  exact Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2))

theorem lifts_comp {M N P : M4} {d : Int} (hd : 0 < d)
    (entries : ∀ i j, prod M N i j = d * P i j)
    {g h : Equiv.Perm Point} (a : Lifts M g) (b : Lifts N h) :
    Lifts P (g * h) := by
  intro x
  obtain ⟨s,hs,ha⟩ := a (h x)
  obtain ⟨t,ht,hb⟩ := b x
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨t * s / d,div_pos (mul_pos ht hs) hd',?_⟩
  intro i
  have matEq : mv M (mv N (hom x.val)) i = (d : ℝ) * mv P (hom x.val) i := by
    unfold mv
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have castEntry (j : Fin 4) : (∑ k, (M i k : ℝ) * (N k j : ℝ)) = d * (P i j : ℝ) := by
      exact_mod_cast entries i j
    simp only [castEntry,mul_assoc]
  have vectorEq : mv M (mv N (hom x.val)) i = t * mv M (hom (h x).val) i := by
    unfold mv; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ * mv N (hom x.val) j = _
    rw [hb]; ring
  rw [vectorEq,ha] at matEq
  change _ = _ * hom (g (h x)).val i
  field_simp [hd'.ne']
  linarith only [matEq]

/-- Cover the generated subgroup with a finite table. Left stability under an
involutive generating set also gives left stability under inverse words. -/
theorem enumeratedClosure {X J A : Type*} (m : J → Equiv.Perm X) (repr : A → Equiv.Perm X)
    (start : ∃ a, repr a = 1) (invol : ∀ i, Function.Involutive (m i))
    (next : ∀ i a, ∃ b, repr b = m i * repr a)
    {g : Equiv.Perm X} (hg : g ∈ Subgroup.closure (Set.range m)) :
    ∃ a, repr a = g := by
  let T := Set.range repr
  have stable : ∀ s ∈ Subgroup.closure (Set.range m), ∀ u ∈ T,
      s * u ∈ T ∧ s⁻¹ * u ∈ T := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨i,rfl⟩ := hs
      rintro u ⟨a,rfl⟩
      have inv : (m i)⁻¹ = m i := by
        ext x
        exact (m i).apply_eq_iff_eq.mp ((m i).apply_symm_apply x |>.trans ((invol i x).symm))
      rw [inv]; exact ⟨next i a,next i a⟩
    | one => intro u hu; simpa using hu
    | mul a b _ _ ha hb =>
      intro u hu; constructor
      · rw [mul_assoc]; exact (ha _ (hb _ hu).1).1
      · rw [mul_inv_rev,mul_assoc]; exact (hb _ (ha _ hu).2).2
    | inv a _ ha =>
      intro u hu; simpa only [inv_inv] using ⟨(ha _ hu).2,(ha _ hu).1⟩
  simpa only [mul_one] using (stable g hg 1 start).1

#print axioms lifts_comp
#print axioms enumeratedClosure
end Census.ResidueFan
