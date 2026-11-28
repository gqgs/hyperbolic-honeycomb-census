import DeadOptionsRup
import P05Chart2DAGArith

namespace Census.P05C3Rup
open TrivialMask TrivialChain TrivialChain.p0_5 TrivialCompact BitRup BitRup.Sparse
attribute [local irreducible] fullSolutions
set_option Elab.async false

def Holds (c : List Nat) := ∀ ids ∈ fullSolutions p0_5, Satisfies (mask ids).testBit c

def bankClause (xs : List Nat) := xs.map (fun i => 2*i)

private theorem falsifies_iff (ids xs : List Nat) :
    ¬ Satisfies (mask ids).testBit (bankClause xs) ↔ below (mask xs) (mask ids)=true := by
  simp only [bankClause,Satisfies,List.mem_map,BitRup.Lit]
  constructor
  · intro h
    apply (below_iff _ _).mpr
    intro i hi
    have mem : i∈xs := by simpa using hi
    by_contra neq
    apply h
    refine ⟨2*i,⟨i,mem,rfl⟩,?_⟩
    simpa using (Bool.eq_false_of_not_eq_true neq)
  · intro sub any
    obtain ⟨_,⟨i,mem,rfl⟩,lit⟩ := any
    have yes := (below_iff _ _).mp sub i (by simpa using mem)
    simpa [yes] using lit

theorem zero_iff (xs : List Nat) : count p0_5 (mask xs)=0 ↔ Holds (bankClause xs) := by
  constructor
  · intro zero ids sol
    apply Classical.byContradiction
    intro no
    exact List.countP_eq_zero.mp zero ids sol ((falsifies_iff ids xs).mp no)
  · intro known
    apply zero_of
    intro ids sub
    exact (falsifies_iff ids xs).mpr sub.2 (known ids sub.1)

def geometry (row : Nat → List Nat) (hint : Nat → Hint) (j : Nat) :=
  check problem index (fun _ => 0) 0 (row j) (hint j)

theorem of_geometry {row hint j} (ok : geometry row hint j=true) : Holds (row j) :=
  fun _ sol => DeadOptions.geometric cleanOptions good_p0_5 index indexed _ _ ok sol

def Span (P : Nat → Prop) (start size : Nat) :=
  ∀ i, start ≤ i → i < start+size → P i

theorem span {test : Nat → Bool} {s n} (ok : (List.range n).all (fun d => test (s+d))=true) :
    Span (fun k => test k=true) s n := by
  intro i lo hi
  have h := List.all_eq_true.mp ok (i-s) (List.mem_range.mpr (show i-s<n by omega))
  simpa only [Nat.add_sub_of_le lo] using h

theorem join {P a n k} (left : Span P a n) (right : Span P (a+n) k) : Span P a (n+k) := by
  intro i lo hi
  by_cases h : i<a+n
  · exact left i lo h
  · exact right i (by omega) (by omega)

theorem finish {row : Nat → List Nat} {base first stop : Nat} {step : Nat → Step}
    (inputs : ∀ j<first,Holds (row j))
    (proofs : Span (fun j => Sparse.pass row base j (step j)=true) first (stop-first))
    (start : first≤stop) (i : Nat) (hi : i<stop) : Holds (row i) :=
  fun ids sol => Sparse.replay _ row base first stop step (fun j h => inputs j h ids sol)
    (fun j a b => proofs j a (by omega)) i hi

#print axioms zero_iff
#print axioms finish
end Census.P05C3Rup
