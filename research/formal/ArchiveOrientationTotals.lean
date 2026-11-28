import ArchiveOrientationSound
import ArchiveOrientationBlocks
import ArchiveCore

namespace Census.ArchiveOrientation
open ArchiveOrientationInput EndpointRegister EndpointLanguage TrivialMask PositiveSearch

/-- A solution of the original selector whose selected tiling admits only
orientation-preserving ambient symmetries. The root and marking are explicit. -/
def RealPreserving (p : Problem) (m : Nat) : Prop :=
  ∃ (hp : p∈suppliedTables) (ids : List Nat) (good : ids∈fullSolutions p) (q : Fin p.n),
    mask ids=m ∧ Preserves hp good q

noncomputable def orientationCount (p : Problem) (xs : List Nat) : Nat := by
  classical exact xs.countP fun m => decide (RealPreserving p m)

theorem realized_iff {p : Problem} (hp : p∈suppliedTables) (q : Fin p.n)
    {h : Header} {xs : List Nat} (st : staticOK p h=true) (cl : clean p=true)
    (has : ∀ m∈xs, m∈(fullSolutions p).map mask) (cov : Covered p h xs) {m} (mem : m∈xs) :
    RealPreserving p m ↔ h.bad &&& m=0 := by
  constructor
  · rintro ⟨hp',ids,good,q',rfl,parity⟩
    by_contra neq
    exact rejecting hp' good st cl q' neq parity
  · intro zero
    obtain ⟨en,pass,word⟩ := cov m mem zero
    obtain ⟨ids,good,bits⟩ := List.mem_map.mp (has m mem)
    exact ⟨hp,ids,good,q,bits,accepting hp good st en pass (bits.trans word.symm) q⟩

theorem count_of_classified {p : Problem} {xs : List Nat} {bad : Nat}
    (h : ∀ m∈xs, RealPreserving p m ↔ bad &&& m=0) :
    orientationCount p xs = Archive.chiralCount bad xs := by
  classical
  apply List.countP_congr
  intro m mem
  change (decide (RealPreserving p m)=true) ↔ ((bad &&& m == 0)=true)
  simpa only [decide_eq_true_eq,beq_iff_eq] using h m mem

theorem odd_classified {p : Problem} {xs : List Nat} {bad : Nat} (w : Word)
    (odd : oddWord p w=true) (allBad : xs.all (fun m => (bad &&& m)!=0)=true)
    (m : Nat) (mem : m∈xs) : RealPreserving p m ↔ bad &&& m=0 := by
  refine ⟨?_,fun zero => False.elim ((bne_iff_ne.mp (List.all_eq_true.mp allBad m mem)) zero)⟩
  rintro ⟨hp,ids,good,q,_,same⟩
  exact (odd_rejects hp good w odd q same).elim

#print axioms realized_iff
#print axioms odd_classified
end Census.ArchiveOrientation
