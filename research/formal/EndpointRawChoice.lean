import EndpointClassification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite

namespace Census.EndpointClassification
open Geometry EndpointRegister
open scoped BigOperators

/-- The same raw selectors used by the original 35-table enumeration, with one
index per entry of the actual output list. The base flag is omitted. -/
abbrev RawChoice := (i : Fin suppliedTables.length) × Fin (fullSolutions (suppliedTables.get i)).length

namespace RawChoice
private theorem has_base : suppliedTables.all (fun p => decide (0 < p.n)) = true := by decide +kernel

def atZero (r : RawChoice) : Presentation :=
  ⟨r.1, r.2, 0, of_decide_eq_true (List.all_eq_true.mp has_base _ (List.get_mem _ _))⟩

def forget (s : Presentation) : RawChoice := ⟨s.1,s.2.1⟩

theorem same_class (s : Presentation) : (atZero (forget s)).classOf = s.classOf := by
  apply Quotient.sound
  exact EndpointLanguage.bases s.supplied s.accepted s.base (atZero (forget s)).base

theorem count : Nat.card RawChoice =
    ∑ i : Fin suppliedTables.length, (fullSolutions (suppliedTables.get i)).length := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]

/-- Every selector at every base occurs in a candidate family precisely when
each original raw selector at base zero compares with some candidate. -/
theorem all_iff_compare {ι : Type*} (named : ι → Presentation) :
    (∀ s : Presentation, ∃ i, (named i).classOf = s.classOf) ↔
    (∀ r : RawChoice, ∃ i, (r.atZero.compare (named i)) = true) := by
  constructor
  · intro all r
    obtain ⟨i,eq⟩ := all r.atZero
    exact ⟨i,(Presentation.compare_iff _ _).mpr (Quotient.exact eq.symm)⟩
  · intro all s
    obtain ⟨i,yes⟩ := all (forget s)
    exact ⟨i, (Quotient.sound (ambient.symm ((Presentation.compare_iff _ _).mp yes))).trans (same_class s)⟩

theorem raw_onto (full : Function.Surjective Presentation.classOf) :
    Function.Surjective (fun r : RawChoice => r.atZero.classOf) := by
  intro x
  obtain ⟨s,rfl⟩ := full x
  exact ⟨forget s, same_class s⟩

theorem upper_of_recovery (full : Function.Surjective Presentation.classOf) :
    Nat.card Classes ≤ ∑ i : Fin suppliedTables.length, (fullSolutions (suppliedTables.get i)).length :=
  (Nat.card_le_card_of_surjective _ (raw_onto full)).trans_eq count

#print axioms same_class
#print axioms all_iff_compare
#print axioms upper_of_recovery
end RawChoice
end Census.EndpointClassification
