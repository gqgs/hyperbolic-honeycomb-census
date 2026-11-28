import TrivialMaskRowConflicts
import TrivialMaskPrefixRules

namespace Census.TrivialMask.RowConflicts
open TrivialChain

/-- A verified polygon forces its closing chart; if that chart conflicts
with an already selected one, the original node is empty. -/
private theorem force_clash (m i : Nat) (need : Forces p2_5 m (2^i))
    (no : Impossible p2_5 (m ||| 2^i)) : Impossible p2_5 m := by
  intro ids sub
  apply no ids
  refine ⟨sub.1,(below_iff _ _).mpr ?_⟩
  intro j bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with h|h
  · exact (below_iff _ _).mp sub.2 j h
  · exact (below_iff _ _).mp (need ids sub) j h

private def chainFail (d : Array Entry) (m : Nat) (w : Witness) : Bool :=
  verifiedPoly && match TrivialChain.p2_5.index w.tail w.start with
    | none => true
    | some i => clashes d (m ||| 2^i) i
where verifiedPoly := TrivialChain.verified p2_5 m w

private theorem chainFail_sound {d : Array Entry} (cert : GoodBook p2_5 d)
    {m : Nat} {w : Witness} (h : chainFail d m w = true) : Impossible p2_5 m := by
  obtain ⟨walk,why⟩ := Bool.and_eq_true_iff.mp h
  cases eq : TrivialChain.p2_5.index w.tail w.start with
  | none =>
    exact TrivialChain.reject TrivialChain.p2_5.cleanOptions _ TrivialChain.p2_5.indexed w walk eq
  | some i =>
    apply force_clash m i
    · exact TrivialChain.force TrivialChain.p2_5.cleanOptions _ TrivialChain.p2_5.indexed w walk eq
    · apply clash_impossible cert
      simpa [eq] using why

/-- Small hint IDs denote prevalidated chart conflicts. Higher IDs
supply a polygon witness. A forced chart uses the same witness array. -/
def compactRules (d : Array Entry) (cert : GoodBook p2_5 d) (hints : Array Witness) : Rules p2_5 where
  reject m k := if k < d.size then clashes d m k else hints[k-d.size]?.any (chainFail d m)
  imply m extra k := hints[k]?.any (fun w => Prefix.implied m extra (.chain w))
  reject_sound m k ok := by
    by_cases small : k < d.size
    · exact clash_impossible cert (by simpa [small] using ok)
    · cases hh : hints[k-d.size]? with
      | none => simp [small,hh] at ok
      | some w => exact chainFail_sound cert (by simpa [small,hh] using ok)
  imply_sound m extra k ok := by
    cases hh : hints[k]? with
    | none => simp [hh] at ok
    | some w => exact Prefix.implied_sound m extra (.chain w) (by simpa [hh] using ok)

def available (d : Array Entry) (m : Nat) (r : List Nat) :=
  r.filter (fun i => !clashes d (2^i ||| m) i)

theorem joinAvailable (d : Array Entry) (cert : GoodBook p2_5 d) (m : Nat)
    (r allowed : List Nat) (n : Nat) (hr : r ∈ p2_5.rows)
    (keep : available d m r = allowed) (parts : Prefix.rowSum m allowed = n) :
    count p2_5 m = n := by
  have split := split_pruned p2_5 good_p2_5 m r hr
    (fun i => clashes d (2^i ||| m) i) (fun _ _ fail => clash_impossible cert fail)
  apply split.trans
  change Prefix.rowSum m (available d m r) = n
  rw [keep]
  exact parts

#print axioms compactRules
end Census.TrivialMask.RowConflicts
