import DirectTreeSource

namespace Census.DirectTreeReuse
open DirectGeometry TrivialChain TrivialMask BitRup.Sparse

/-- The old implication's premises and conclusion must both match the new
one. A citation to an old branch label alone would be insufficient. -/
def same (a b : Rule) := a.need == b.need && a.add == b.add

private theorem eq_of_same (a b : Rule) (ok : same a b = true) : a = b := by
  cases a with
  | mk n c =>
    cases b with
    | mk m d =>
      simp only [same,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      rfl

def test (old : Nat → Rule) (size : Nat) (cite : Nat → Nat)
    (db : Nat → Rule) (fallback : Nat → Bool) (j : Nat) :=
  if cite j < size then same (old (cite j)) (db j) else fallback j

/-- Previously checked Horn implications are global statements about every
original marking, irrespective of the subtree that first required them. -/
theorem rules {p : Problem} {old db : Nat → Rule} {size n : Nat} {cite : Nat → Nat}
    {fallback : Nat → Bool} (verified : ∀ j < size, Valid p (old j))
    (step : ∀ j, (∀ i < j, Valid p (db i)) → fallback j = true → Valid p (db j))
    (tests : ∀ j < n, test old size cite db fallback j = true) :
    ∀ j < n, Valid p (db j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    have got := tests j hj
    by_cases cited : cite j < size
    · have eq := eq_of_same _ _ (show same (old (cite j)) (db j) = true by
        simpa only [test,if_pos cited] using got)
      exact eq ▸ verified _ cited
    · exact step j (fun i hi => ih i hi (Nat.lt_trans hi hj))
        (by simpa only [test,if_neg cited] using got)

theorem fallback {p : Problem} (clean : PositiveSearch.clean p = true) {index : Index}
    (rep : Represents p index) {raw : Nat → List Nat} {n : Nat}
    (original : ∀ ids ∈ fullSolutions p, ∀ i < n, Satisfies (mask ids).testBit (raw i))
    {ref : Nat → Nat} {db : Nat → Rule} {ev : Nat → Proof} (j : Nat)
    (prior : ∀ i < j, Valid p (db i))
    (check : DirectTreeSource.ok p index raw n ref db ev j = true) : Valid p (db j) := by
  by_cases use : ref j < n
  · exact DirectTreeSource.from_clause (fun ids hi => original ids hi _ use)
      (by simpa only [DirectTreeSource.ok,if_pos use] using check)
  · exact rule_sound clean rep prior (ev j) (by simpa only [DirectTreeSource.ok,if_neg use] using check)

#print axioms rules
#print axioms fallback
end Census.DirectTreeReuse
