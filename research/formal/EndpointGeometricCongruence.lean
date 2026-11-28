import EndpointLanguageCompare
import EndpointLanguageInverse
import UniversalFlagRankZero
import UniversalFlagRankThree

/-! A finite test for full ambient congruence of the globally realized
marked selectors. This does not assume matching vertex stabilizers,
labelled roots, or equal sizes of finite state sets. -/
namespace Census.EndpointLanguage
open Geometry Geometry.Recovery RegisterGauge RegisterMarks UniversalSite UniversalCell EndpointRegister EndpointContinuation FlagDevelopment.Models

theorem intrinsic_moves {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)
    {q : Fin p.n} (dev : Develops hp a q) (elig : Eligible (family hp a q)) :
    Intertwines hp a elig := by
  intro u r
  fin_cases r
  · exact physicalFlag_zero hp a u
  · exact physicalFlag_internal hp a u 1 (Or.inl rfl)
  · exact physicalFlag_internal hp a u 2 (Or.inr rfl)
  · exact physicalFlag_three hp a dev elig u

theorem ambient_iff_compare {p p' : Problem} {e e' : Nat}
    (hp : p∈suppliedTables) (a : Accepted p e) (ht : p'∈suppliedTables) (b : Accepted p' e')
    {q : Fin p.n} {q' : Fin p'.n}
    (da : Develops hp a q) (ea : Eligible (family hp a q))
    (db : Develops ht b q') (eb : Eligible (family ht b q')) :
    (∃ g : Motion, maps g (family hp a q) (family ht b q')) ↔ compareRoots a b q=true := by
  rw [compareRoots_iff a b hp q]
  constructor
  · rintro ⟨g,m⟩
    exact language_of_motion hp a ht b ea eb (intrinsic_moves hp a da ea) (intrinsic_moves ht b db eb) g m
  · exact unrooted hp a ht b q q'

variable {p : Problem} (hp : p∈suppliedTables) {ids : List Nat} (good : ids∈fullSolutions p)

noncomputable def packed := (eligible_of_solution hp good).choose
theorem assembly : assembled p ids=some (packed hp good) := (eligible_of_solution hp good).choose_spec.1
noncomputable def endpoint : Accepted p (packed hp good) := (eligible_of_solution hp good).choose_spec.2.choose

theorem global (q : Fin p.n) :
    Develops hp (endpoint hp good) q ∧ FaceToFace hp (endpoint hp good) q ∧ Eligible (family hp (endpoint hp good) q) :=
  (eligible_of_solution hp good).choose_spec.2.choose_spec q

noncomputable def tiling (q : Fin p.n) : Tiling := ⟨_,(global hp good q).2.2⟩

/-- For two selections from the original 35-table family there are no
open geometric hypotheses in the ambient equivalence test. -/
theorem selected_congruence {p' : Problem} (ht : p'∈suppliedTables) {ids' : List Nat}
    (other : ids'∈fullSolutions p') (q : Fin p.n) (q' : Fin p'.n) :
    ambient.r (tiling hp good q) (tiling ht other q') ↔
      compareRoots (endpoint hp good) (endpoint ht other) q=true :=
  ambient_iff_compare hp _ ht _ (global hp good q).1 (global hp good q).2.2
    (global ht other q').1 (global ht other q').2.2

#print axioms ambient_iff_compare
#print axioms selected_congruence
end Census.EndpointLanguage
