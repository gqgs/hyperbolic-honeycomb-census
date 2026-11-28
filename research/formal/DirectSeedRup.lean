import DeadOptionsRup
import TrivialMaskReplay

namespace Census.DirectSeedRup
open TrivialMask TrivialCompact TrivialChain BitRup BitRup.Sparse

/-- The two unit cases have separate roles. An absent option needs a prior
proof for every original marking. A required option must occur in the seed
whose own branch is being counted. -/
inductive Source where
  | geo (h : Hint)
  | absent (i : Nat)
  | required (i : Nat)

def checkSource (p : Problem) (index : Index) (known : List Nat) (seed : Nat)
    (raw : List Nat) : Source → Bool
  | .geo h => check p index (fun _ => 0) 0 raw h
  | .absent i => decide (i ∈ known ∧ raw = [2*i])
  | .required i => seed.testBit i && (raw == [2*i+1])

theorem source_sound {p : Problem} {index : Index} (clean : PositiveSearch.clean p = true)
    (good : Good p) (rep : Represents p index) {known : List Nat}
    (absent : ∀ ids ∈ fullSolutions p, ∀ i ∈ known, i ∉ ids)
    {seed : Nat} {ids : List Nat} (real : Subproblem p seed ids)
    {raw : List Nat} (s : Source) (h : checkSource p index known seed raw s = true) :
    Satisfies (mask ids).testBit raw := by
  cases s with
  | geo hnt => exact DeadOptions.geometric clean good index rep raw hnt h real.1
  | absent i =>
    obtain ⟨mem, rfl⟩ := of_decide_eq_true h
    exact DeadOptions.single_clause (absent ids real.1 i mem)
  | required i =>
    obtain ⟨bit,eq⟩ := Bool.and_eq_true_iff.mp h
    have same : raw = [2*i+1] := beq_iff_eq.mp eq
    subst raw
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have chosen := (below_iff _ _).mp real.2 i bit
    have div : (2*i+1)/2 = i := by omega
    simpa [Lit,div] using chosen

/-- A RUP refutation with only geometric clauses, already proved absent
units and the marked seed removes the entire branch from the selector. -/
theorem zero {p : Problem} {index : Index} (clean : PositiveSearch.clean p = true)
    (good : Good p) (rep : Represents p index) {known : List Nat}
    (absent : ∀ ids ∈ fullSolutions p, ∀ i ∈ known, i ∉ ids)
    {seed n stop radix : Nat} {raw : Nat → List Nat} {s : Nat → Source}
    {hints : Nat → Step}
    (inputs : ∀ i < n, checkSource p index known seed (raw i) (s i) = true)
    (checks : ∀ i, n ≤ i → i < stop → Sparse.pass raw radix i (hints i) = true)
    (last : Nat) (lt : last < stop) (empty : raw last = []) :
    count p seed = 0 := by
  apply zero_of
  intro ids real
  have verified := Sparse.replay (mask ids).testBit raw radix n stop hints
    (fun i hi => source_sound clean good rep absent real (s i) (inputs i hi)) checks last lt
  rw [empty] at verified
  exact DeadOptions.empty verified

/-- An already checked partial geometric bank can supply the input directly
when its actual signed clause equals the one used in propagation. -/
theorem cited {p : Problem} {index : Index} (clean : PositiveSearch.clean p = true)
    (good : Good p) (rep : Represents p index) {known : List Nat}
    (absent : ∀ ids ∈ fullSolutions p, ∀ i ∈ known, i ∉ ids)
    {seed n stop radix size : Nat} {raw bank : Nat → List Nat}
    {ref : Nat → Nat} {s : Nat → Source} {hints : Nat → Step}
    (original : ∀ ids ∈ fullSolutions p, ∀ i < size, Satisfies (mask ids).testBit (bank i))
    (inputs : ∀ i < n, (if ref i < size then raw i == bank (ref i)
      else checkSource p index known seed (raw i) (s i)) = true)
    (checks : ∀ i, n ≤ i → i < stop → Sparse.pass raw radix i (hints i) = true)
    (last : Nat) (lt : last < stop) (empty : raw last = []) :
    count p seed = 0 := by
  apply zero_of
  intro ids real
  have inputsOK (i : Nat) (hi : i < n) : Satisfies (mask ids).testBit (raw i) := by
    have ck := inputs i hi
    by_cases inside : ref i < size
    · simp only [if_pos inside,beq_iff_eq] at ck
      rw [ck]
      exact original ids real.1 (ref i) inside
    · exact source_sound clean good rep absent real (s i) (by simpa only [if_neg inside] using ck)
  have verified := Sparse.replay (mask ids).testBit raw radix n stop hints inputsOK checks last lt
  rw [empty] at verified
  exact DeadOptions.empty verified

#print axioms cited
#print axioms zero
end Census.DirectSeedRup
