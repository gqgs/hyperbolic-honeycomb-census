import GeometricOrientedFiber
import Mathlib.Algebra.BigOperators.Fin

namespace Census.Geometry.Orientation
open scoped BigOperators

/-- Proper classes whose full ambient class is represented by one of the named
tilings. This includes the mirror of each named representative. -/
def ProperAbove {ι : Type*} (f : ι → Tiling) :=
  {y : Quotient oriented // ∃ i, forgetOrientation y = Quotient.mk ambient (f i)}

private def assemble {ι : Type*} (f : ι → Tiling) (z : Σ i, Fiber (f i)) : ProperAbove f :=
  ⟨z.2.val,z.1,z.2.property⟩

private theorem bijective {ι : Type*} (f : ι → Tiling)
    (inj : Function.Injective (fun i => Quotient.mk ambient (f i))) :
    Function.Bijective (assemble f) := by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have value : u.val=v.val := congrArg Subtype.val eq
    have idx : i=j := inj (u.property.symm.trans ((congrArg forgetOrientation value).trans v.property))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext value)
  · rintro ⟨y,i,h⟩
    exact ⟨⟨i,y,h⟩,rfl⟩

private theorem finite_fiber (X : Tiling) : Finite (Fiber X) := by
  let f : Bool → Fiber X := fun b => if b then reflected X else original X
  apply Finite.of_surjective f
  intro y
  rcases fiber_cases X y with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

private theorem count_sum {α : Type*} (pred : α → Bool) (xs : List α) :
    (∑ i : Fin xs.length, if pred (xs.get i) then 2 else 1) =
    xs.length + xs.countP pred := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length+1), if pred ((x::xs).get i) then 2 else 1) = _
    rw [Fin.sum_univ_succ]
    rw [List.countP_cons]
    change (if pred x then 2 else 1) + (∑ i : Fin xs.length, if pred (xs.get i) then 2 else 1) =
        xs.length + 1 + (xs.countP pred + if pred x then 1 else 0)
    rw [ih]
    cases e : pred x <;> simp [e] <;> omega

/-- Count proper classes over any provably distinct indexed list. No assumption
of completeness of that list in the set of all tilings is required. -/
theorem properAbove_card {α : Type*} (xs : List α) (pred : α → Bool) (f : Fin xs.length → Tiling)
    (inj : Function.Injective (fun i => Quotient.mk ambient (f i)))
    (sense : ∀ i, ¬HasImproper (f i) ↔ pred (xs.get i)=true) :
    Nat.card (ProperAbove f) = xs.length + xs.countP pred := by
  classical
  letI : ∀ i, Finite (Fiber (f i)) := fun i => finite_fiber (f i)
  have e := (Equiv.ofBijective (assemble f) (bijective f inj)).symm
  rw [Nat.card_congr e,Nat.card_sigma,←count_sum pred xs]
  apply Finset.sum_congr rfl
  intro i _
  rw [fiber_card]
  by_cases h : HasImproper (f i)
  · have np : ¬pred (xs.get i)=true := fun hp => (sense i).mpr hp h
    rw [if_pos h,if_neg np]
  · rw [if_neg h,if_pos ((sense i).mp h)]

theorem embed_proper {ι : Type*} {f : ι → Tiling} {n : Nat} (hn : 0<n)
    (card : Nat.card (ProperAbove f)=n) : Nonempty (Fin n ↪ Quotient oriented) := by
  classical
  letI : Finite (ProperAbove f) := (Nat.card_pos_iff.mp (card.symm ▸ hn)).2
  letI := Fintype.ofFinite (ProperAbove f)
  have size : Fintype.card (ProperAbove f)=n := by simpa only [Nat.card_eq_fintype_card] using card
  let e : ProperAbove f ≃ Fin n := Fintype.equivFinOfCardEq size
  exact ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _)⟩

#print axioms properAbove_card
#print axioms embed_proper
end Census.Geometry.Orientation
