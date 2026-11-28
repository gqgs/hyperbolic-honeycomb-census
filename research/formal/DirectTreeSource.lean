import DirectGeometryRules
import BitRupSparse

namespace Census.DirectTreeSource
open DirectGeometry TrivialMask BitRup BitRup.Sparse TrivialChain

/-- The signed source clause implies this Horn rule if its negative options
are required and any of its positive options equals the sole conclusion. -/
def fits (r : Rule) (c : List Nat) : Bool := c.all fun k =>
  if k%2=1 then r.add == 2^(k/2) else r.need.testBit (k/2)

theorem from_clause {p : Problem} {r : Rule} {c : List Nat}
    (semantic : ∀ ids∈fullSolutions p, Satisfies (mask ids).testBit c)
    (ok : fits r c=true) : Valid p r := by
  intro ids sub
  obtain ⟨k,hk,holds⟩ := semantic ids sub.1
  have yes := List.all_eq_true.mp ok k hk
  by_cases pos : k%2=1
  · simp only [if_pos pos,beq_iff_eq] at yes
    have bit : (mask ids).testBit (k/2)=true := by simpa only [Lit,pos,decide_true] using holds
    rw [yes]
    refine ⟨Nat.ne_of_gt (Nat.two_pow_pos _),(below_iff _ _).mpr ?_⟩
    intro i h
    have equal : k/2=i := by simpa [Nat.testBit_two_pow] using h
    exact equal ▸ bit
  · simp only [if_neg pos] at yes
    have bit := (below_iff _ _).mp sub.2 (k/2) yes
    have off : (mask ids).testBit (k/2)=false := by simpa only [Lit,pos,decide_false] using holds
    simp [bit] at off

def ok (p : Problem) (index : Index) (raw : Nat → List Nat) (n : Nat) (ref : Nat → Nat)
    (db : Nat → Rule) (w : Nat → Proof) (j : Nat) :=
  if ref j<n then fits (db j) (raw (ref j)) else ruleOK p index db j (w j)

/-- Extend a previously checked original input prefix with independent direct
polygon, clash or older-rule tapes wherever the prefix supplies no clause. -/
theorem rules {p : Problem} (clean : PositiveSearch.clean p = true) {index : Index}
    (rep : Represents p index) {raw : Nat → List Nat} {n : Nat}
    (valid : ∀ ids∈fullSolutions p, ∀ j<n, Satisfies (mask ids).testBit (raw j))
    {ref : Nat → Nat} {db : Nat → Rule} {w : Nat → Proof} {lim : Nat}
    (pass : ∀ j<lim, ok p index raw n ref db w j=true) : ∀ j<lim, Valid p (db j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro lt
    have h := pass j lt
    by_cases found : ref j<n
    · exact from_clause (fun ids hi => valid ids hi _ found) (by simpa only [ok,if_pos found] using h)
    · exact rule_sound clean rep (fun i hi => ih i hi (Nat.lt_trans hi lt)) (w j)
        (by simpa only [ok,if_neg found] using h)

#print axioms rules
end Census.DirectTreeSource
