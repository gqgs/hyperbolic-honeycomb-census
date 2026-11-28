import P05Chart2Cut

namespace Census.P05Chart2
open TrivialMask P05UpperRows TrivialChain TrivialChain.p0_5

attribute [local irreducible] fullSolutions
set_option Elab.async false
set_option maxRecDepth 12000

private theorem tight {α : Type} {p q : α → Bool} (incl : ∀ x, q x=true → p x=true)
    (xs : List α) (eq : xs.countP p=xs.countP q) :
    ∀ x∈xs, p x=true → q x=true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have le : xs.countP q ≤ xs.countP p := List.countP_mono_left fun x _ h => incl x h
    cases hp : p a <;> cases hq : q a
    · simp only [List.countP_cons,hp,hq,if_false,Nat.add_zero,Bool.false_eq_true] at eq
      exact List.forall_mem_cons.mpr ⟨fun h => by simp [hp] at h, ih eq⟩
    · exact False.elim (by simpa [hp] using incl a hq)
    · simp [hp,hq] at eq
      omega
    · simp [hp,hq] at eq
      exact List.forall_mem_cons.mpr ⟨fun _ => hq,ih eq⟩

private theorem belowOr (a b c : Nat) : below (a ||| b) c = (below a c && below b c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [below_iff,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩,
    fun ⟨h,k⟩ i hi => hi.elim (h i) (k i)⟩

/-- Equality after adjoining a required mask persists under any number of
additional restrictions. Duplicate selectors are counted with multiplicity. -/
theorem refine_force {p : Problem} {a f : Nat} (same : count p a=count p (f ||| a)) (d : Nat) :
    count p (d ||| a)=count p (d ||| (f ||| a)) := by
  have all := tight (p:=fun ids => below a (mask ids)) (q:=fun ids => below (f ||| a) (mask ids))
    (by
      intro ids h
      change below (f ||| a) (mask ids)=true at h
      rw [belowOr] at h
      exact (Bool.and_eq_true_iff.mp h).2) (fullSolutions p) same
  apply List.countP_congr
  intro ids mem
  simp only [belowOr,Bool.and_eq_true]
  constructor
  · rintro ⟨dd,aa⟩
    have hh := all ids mem aa
    change below (f ||| a) (mask ids)=true at hh
    rw [belowOr,Bool.and_eq_true] at hh
    exact ⟨dd,hh⟩
  · exact fun h => ⟨h.1,h.2.2⟩

private theorem refine389 (s : Nat) (w : Witness) (ok : verified problem (s ||| (2^351 ||| 2^2)) w=true)
    (ends : index w.tail w.start=some 389) : count problem (s ||| 2^2) =
    count problem ((s ||| (2^351 ||| 2^2)) ||| 2^389) :=
  (refine_force forced351 s).trans (close_eq _ 389 w ok ends)

/-- The original order-six polygon based at flag 144 fixes chart 389 in both residual roots. -/
theorem pair50_closed : count problem (2^50 ||| 2^2)=count problem (mask [389,351,50,2]) :=
  refine389 (2^50) ⟨144,[2,50,2,50,351],204⟩ (by decide +kernel) (by decide +kernel)

theorem pair51_closed : count problem (2^51 ||| 2^2)=count problem (mask [389,351,51,2]) :=
  refine389 (2^51) ⟨144,[2,51,2,51,351],204⟩ (by decide +kernel) (by decide +kernel)

#print axioms refine_force
#print axioms pair50_closed
#print axioms pair51_closed
end Census.P05Chart2
