import trivial_search_compact
import TrivialMaskTables

/-! A compulsory orbit row all of whose options are incompatible with v
excludes v in every valid marking.  The integer in each certificate pair is
zero for a domain clash and one plus the starting flag for a polygon test.
A zero blocker limit prevents any use of the list of known markings. -/
namespace Census.DeadOptions
open PositiveSearch EndpointPartition TrivialMask TrivialChain TrivialCompact BitRup.Sparse

def pairClause (v k : Nat) := [2 * max v k, 2 * min v k]

def pairHint (n : Nat) : Hint := if n = 0 then .clash else .polygon (n-1)

def rowOK (p : Problem) (index : Index) (v j : Nat) (facts : List (Nat × Nat)) : Bool :=
  (p.rows[j]? == some (facts.map Prod.fst)) &&
  facts.all (fun f => check p index (fun _ => 0) 0 (pairClause v f.1) (pairHint f.2))

theorem row_excludes {p : Problem} (hc : clean p=true) (good : Good p)
    (index : Index) (rep : Represents p index) (v j : Nat) (facts : List (Nat × Nat))
    (checked : rowOK p index v j facts=true) {ids : List Nat} (sol : ids∈fullSolutions p) :
    v ∉ ids := by
  obtain ⟨row,test⟩ := Bool.and_eq_true_iff.mp checked
  have hr : facts.map Prod.fst ∈ p.rows := List.mem_of_getElem? (beq_iff_eq.mp row)
  obtain ⟨k,hit⟩ := one_hit good sol hr
  have hk : k ∈ (facts.map Prod.fst).filter (mask ids).testBit := by simp [hit]
  obtain ⟨member,bit⟩ := List.mem_filter.mp hk
  have ik : k ∈ ids := by simpa using bit
  obtain ⟨f,inf,eq⟩ := List.mem_map.mp member
  have ptest := List.all_eq_true.mp test f inf
  have sat := clause_sound p hc good index rep (fun _ => 0) 0 ids sol
    (fun b h => (Nat.not_lt_zero b h).elim) (pairClause v f.1) (pairHint f.2) ptest
  rw [eq] at sat
  intro iv
  have deny (i : Nat) (hi : i ∈ ids) : ¬ BitRup.Lit (mask ids).testBit (2*i) := by
    simp [BitRup.Lit,hi]
  obtain ⟨l,mem,yes⟩ := sat
  change l ∈ [2 * max v k, 2 * min v k] at mem
  by_cases le : v ≤ k
  · simp [Nat.max_eq_right le,Nat.min_eq_left le] at mem
    rcases mem with rfl | rfl
    · exact deny _ ik yes
    · exact deny _ iv yes
  · have lt := Nat.le_of_lt (Nat.lt_of_not_ge le)
    simp [Nat.max_eq_left lt,Nat.min_eq_right lt] at mem
    rcases mem with rfl | rfl
    · exact deny _ iv yes
    · exact deny _ ik yes

theorem excludes_cons {ids : List Nat} {v : Nat} {vs : List Nat} (h : v ∉ ids)
    (hs : ∀ i ∈ vs, i ∉ ids) : ∀ i ∈ v::vs, i ∉ ids := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | inTail
  · exact h
  · exact hs _ inTail

#print axioms row_excludes
end Census.DeadOptions
