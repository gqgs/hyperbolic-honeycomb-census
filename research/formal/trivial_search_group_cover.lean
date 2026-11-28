import trivial_search_cover
import TrivialMaskCompactData

namespace Census.TrivialCompact.GroupCover
open TrivialMask RowConflicts TrivialChain

/-- Every original marked solution extending this seed is one of the displayed masks. -/
def Covers (m : Nat) (out : List Nat) : Prop :=
  ∀ ids, Subproblem p2_5 m ids → mask ids ∈ out

private theorem unionBits {a b z : Nat} (l : below a z=true) (r : below b z=true) :
    below (a ||| b) z=true := by
  apply (below_iff _ _).mpr
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim ((below_iff _ _).mp l i) ((below_iff _ _).mp r i)

theorem dead {m out} (bad : Impossible p2_5 m) : Covers m out :=
  fun ids sub => False.elim (bad ids sub)

theorem finish {m out} (rows : rowOK p2_5 m=true) (inList : m∈out) : Covers m out :=
  fun ids sub => (equality_of_rowOK good_p2_5 sub.1 rows sub.2).symm ▸ inList

theorem step {m extra out} (f : Forces p2_5 m extra) (more : Covers (m ||| extra) out) :
    Covers m out := fun ids sub => more ids ⟨sub.1, unionBits sub.2 (f ids sub)⟩

theorem need {m i : Nat} (w : Witness) (ok : TrivialChain.verified Census.p2_5 m w=true)
    (hit : TrivialChain.p2_5.index w.tail w.start=some i) : Forces Census.p2_5 m (2^i) :=
  force TrivialChain.p2_5.cleanOptions _ TrivialChain.p2_5.indexed w ok hit

theorem missing {m : Nat} (w : Witness) (ok : TrivialChain.verified Census.p2_5 m w=true)
    (miss : TrivialChain.p2_5.index w.tail w.start=none) : Impossible Census.p2_5 m :=
  reject TrivialChain.p2_5.cleanOptions _ TrivialChain.p2_5.indexed w ok miss

def Children (m : Nat) (out r : List Nat) : Prop := ∀ i∈r, Covers (2^i ||| m) out

theorem empty {m out} : Children m out [] := by simp [Children]

theorem more {m out r i} (head : Covers (2^i ||| m) out) (tail : Children m out r) :
    Children m out (i::r) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | rest
  · exact head
  · exact tail j rest

theorem casesOn {m out} (j : Nat) (r allowed : List Nat)
    (atRow : Census.p2_5.rows[j]? = some r) (keep : available data m r=allowed)
    (children : Children m out allowed) : Covers m out := by
  intro ids sub
  obtain ⟨i,only⟩ := one_hit good_p2_5 sub.1 (List.mem_of_getElem? atRow)
  have ir := List.mem_filter.mp (show i∈r.filter (mask ids).testBit by rw [only]; simp)
  have bit : below (2^i) (mask ids)=true := by
    apply (below_iff _ _).mpr
    intro k hk
    have eq : i=k := by simpa [Nat.testBit_two_pow] using hk
    exact eq ▸ ir.2
  have child : Subproblem Census.p2_5 (2^i ||| m) ids := ⟨sub.1,unionBits bit sub.2⟩
  have allowed_i : i ∈ available data m r := by
    apply List.mem_filter.mpr
    refine ⟨ir.1,?_⟩
    cases hc : clashes data (2^i ||| m) i
    · rfl
    · exact False.elim (clash_impossible certified hc ids child)
  exact children i (keep ▸ allowed_i) ids child

#print axioms casesOn
end Census.TrivialCompact.GroupCover
