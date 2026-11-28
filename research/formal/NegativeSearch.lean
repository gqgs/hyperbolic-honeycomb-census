import Finite
namespace Census

/-- Test the leaves of the same branching rule as selections, returning as soon
as a valid endpoint list is found. This Boolean avoids constructing the list. -/
def rejects (p : Problem) : List (List Nat) → List Nat → Bool
  | [], ids => !(valid p ids)
  | r :: rs, ids => if r.any (fun i => ids.contains i) then rejects p rs ids
      else r.all (fun i => rejects p rs (i::ids))

theorem rejects_iff (p : Problem) (rs : List (List Nat)) (ids : List Nat) :
    rejects p rs ids = true ↔ ∀ out ∈ selections rs ids, valid p out = false := by
  induction rs generalizing ids with
  | nil => simp [rejects,selections]
  | cons r rs ih =>
    rw [rejects,selections]
    split
    · apply ih
    · simp only [List.all_eq_true,ih,List.mem_flatMap]
      constructor
      · rintro h out ⟨i,hi,ho⟩; exact h i hi out ho
      · intro h i hi out ho; exact h out ⟨i,hi,ho⟩

theorem rejects_prefix (p : Problem) (first rest : List (List Nat)) (ids : List Nat) :
    rejects p (first ++ rest) ids = true ↔
      ∀ t ∈ selections first ids, rejects p rest t = true := by
  induction first generalizing ids with
  | nil => simp [selections]
  | cons r rs ih =>
    rw [List.cons_append,rejects,selections]
    split
    · apply ih
    · simp only [List.all_eq_true,ih,List.mem_flatMap]
      constructor
      · rintro h out ⟨i,hi,ho⟩; exact h i hi out ho
      · intro h i hi out ho; exact h out ⟨i,hi,ho⟩

theorem noSolutions_of_rejects (p : Problem) (h : rejects p p.rows [] = true) :
    (fullSolutions p).length = 0 := by
  have ne := (rejects_iff p _ _).mp h
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨hm,hv⟩ := List.mem_filter.mp ha
  simp [ne a hm] at hv

#print axioms noSolutions_of_rejects
end Census
