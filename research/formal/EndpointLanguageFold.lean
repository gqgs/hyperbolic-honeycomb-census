import EndpointLanguageGeometry
import TrivialMaskLeaf

/-! Bisimulation certificates and projections of finite flag machines.
A certified fold can identify unequal numbers of states while preserving
the complete developed model mosaic. -/
namespace Census.EndpointLanguage
open RegisterGauge UniversalCell UniversalSite EndpointRegister TrivialMask
variable {p p' : Problem} {e e' : Nat} (a : Accepted p e) (b : Accepted p' e')

def Bisimulation (R : Fin p.n → Fin p'.n → Bool) : Prop :=
  ∀ i j, R i j=true → stateType i=stateType j ∧ ∀ r, R (a.rank r i) (b.rank r j)=true

/-- Existence of a finite Boolean matrix with the indicated entry and
transition closure exactly characterizes equality on all rank words. -/
theorem same_iff_matrix (i : Fin p.n) (j : Fin p'.n) :
    Same a b i j ↔ ∃ R, R i j=true ∧ Bisimulation a b R := by
  classical
  constructor
  · intro h
    refine ⟨fun u v => decide (Same a b u v),decide_eq_true h,?_⟩
    intro u v ok
    have all := of_decide_eq_true ok
    exact ⟨all [],fun r => decide_eq_true (show Same a b (a.rank r u) (b.rank r v) from fun w => all (r::w))⟩
  · rintro ⟨R,root,closed⟩ w
    induction w generalizing i j with
    | nil => exact (closed _ _ root).1
    | cons r w ih => exact ih _ _ ((closed _ _ root).2 r)

theorem same_of_projection (F : Fin p.n → Fin p'.n)
    (tag : ∀ i, stateType i=stateType (F i))
    (steps : ∀ i r, F (a.rank r i)=b.rank r (F i)) (i : Fin p.n) : Same a b i (F i) := by
  apply (same_iff_matrix a b _ _).mpr
  refine ⟨fun u v => decide (F u=v),by simp,?_⟩
  intro u v h
  cases of_decide_eq_true h
  exact ⟨tag u,fun r => decide_eq_true (steps u r)⟩

/-- A checked single path through the original row selector witnesses
membership directly, even for a table too large to enumerate in full. -/
theorem trace_selects {out : List Nat} (m : Nat) (rows : List (List Nat)) (seed : List Nat)
    (hit : trace m rows seed=some out) : out∈selections rows seed := by
  induction rows generalizing seed with
  | nil => simpa [trace,selections] using (congrArg Option.toList hit).symm
  | cons r rs ih =>
    by_cases old : r.any (fun i => seed.contains i)=true
    · simp only [trace,old,if_true] at hit
      simpa only [selections,old,if_true] using ih seed hit
    · simp only [trace,old] at hit
      cases h : r.find? m.testBit with
      | none => simp [h] at hit
      | some z =>
        simp only [h,Option.bind_some] at hit
        rw [selections,if_neg old]
        exact List.mem_flatMap.mpr ⟨z,List.mem_of_find?_eq_some h,ih _ hit⟩

#print axioms same_iff_matrix
#print axioms same_of_projection
#print axioms trace_selects
end Census.EndpointLanguage
