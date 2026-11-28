import P05C3Input
import FiberComplement

namespace Census.P05C3Rup
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
attribute [local irreducible] fullSolutions
set_option Elab.async false

def OutsideKeys (keys : Nat → List Nat) (n : Nat) (ids : List Nat) :=
  ∀ j<n, Sat (mask ids).testBit (FiberComplement.negative (keys j))

def Covered (keys : Nat → List Nat) (n : Nat) (c : List Nat) :=
  ∀ ids ∈ fullSolutions p0_5, OutsideKeys keys n ids → Satisfies (mask ids).testBit c

inductive Source where
  | known (h : Input)
  | outside (j : Nat)
deriving Inhabited

def checkedSource (row : Nat → List Nat) (keys : Nat → List Nat) (n : Nat) (src : Nat → Source) (j : Nat) :=
  match src j with
  | .known h => inputOK row (fun _ => h) j
  | .outside k => decide (k<n) && bankClause (keys k)==row j

theorem covered_input {row keys n src j} (h : checkedSource row keys n src j=true) :
    Covered keys n (row j) := by
  intro ids valid outside
  cases e : src j with
  | known f => exact input_holds (source:=fun _ => f) (by simpa [checkedSource,e] using h) ids valid
  | outside k =>
    obtain ⟨bound,eq⟩ : k<n ∧ bankClause (keys k)=row j := by
      simpa only [checkedSource,e,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h
    rw [←eq,←sat_bits]
    simpa only [bankClause,←FiberComplement.bits_eq,FiberComplement.negative] using outside k bound

theorem finish_off {row : Nat → List Nat} {keys : Nat → List Nat} {n base first stop : Nat}
    {step : Nat → Step} (inputs : ∀ j<first,Covered keys n (row j))
    (proofs : Span (fun j => Sparse.pass row base j (step j)=true) first (stop-first))
    (start : first≤stop) (i : Nat) (hi : i<stop) : Covered keys n (row i) :=
  fun ids sol off => Sparse.replay _ row base first stop step (fun j h => inputs j h ids sol off)
    (fun j a b => proofs j a (by omega)) i hi

theorem bounded {keys : Nat → List Nat} {n : Nat} {s : List Nat} {actual : List Nat}
    (rows : actual=problem.rows.map mask) (complete : ∀ j<n, DirectTreeUpper.hits actual (mask (keys j))=true)
    (refuted : Covered keys n (bankClause s)) : count p0_5 (mask s)≤n := by
  apply FiberComplement.bound good_p0_5 _ n keys actual rows complete
  intro ids real outside
  obtain ⟨_,member,lit⟩ := refuted ids real.1 outside
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp member
  have yes := (below_iff _ _).mp real.2 i (by simpa using mem)
  simpa [BitRup.Lit,yes] using lit

#print axioms covered_input
#print axioms bounded
end Census.P05C3Rup
