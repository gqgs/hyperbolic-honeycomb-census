import trivial_search_p2_5
import TrivialMaskTables

namespace Census.TrivialMask.Prefix
open PositiveSearch TrivialChain

inductive Hint where
  | clash (i j x : Nat)
  | chain (w : TrivialChain.Witness)
deriving Inhabited

def rejected (m : Nat) : Hint → Bool
  | .clash i j x => m.testBit i && m.testBit j && bad p2_5 [i,j] (.clash i j x)
  | .chain w => verified p2_5 m w && (TrivialChain.p2_5.index w.tail w.start).isNone

def implied (m extra : Nat) : Hint → Bool
  | .clash .. => false
  | .chain w => verified p2_5 m w &&
      (TrivialChain.p2_5.index w.tail w.start).any fun i => extra == 2^i

theorem rejected_sound (m : Nat) (h : Hint) (ok : rejected m h = true) : Impossible p2_5 m := by
  cases h with
  | chain w =>
    obtain ⟨walk,missing⟩ := Bool.and_eq_true_iff.mp ok
    exact TrivialChain.reject TrivialChain.p2_5.cleanOptions _ TrivialChain.p2_5.indexed
      w walk (Option.isNone_iff_eq_none.mp missing)
  | clash i j x =>
    simp only [rejected,Bool.and_eq_true] at ok
    intro ids sub
    have fromMask (k : Nat) (b : m.testBit k = true) : k ∈ ids := by
      simpa using (below_iff _ _).mp sub.2 k b
    have badOut := illegal_superset TrivialChain.p2_5.cleanOptions
      (ids := [i,j]) (out := ids) (by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | q
        · exact fromMask _ ok.1.1
        · have eq := List.mem_singleton.mp q
          exact eq ▸ fromMask _ ok.1.2) (.clash i j x) ok.2
    have pass := (List.mem_filter.mp sub.1).2
    simp [pass] at badOut

theorem implied_sound (m extra : Nat) (h : Hint) (ok : implied m extra h = true) :
    Forces p2_5 m extra := by
  cases h with
  | clash i j x => simp [implied] at ok
  | chain w =>
    obtain ⟨walk,success⟩ := Bool.and_eq_true_iff.mp ok
    cases hh : TrivialChain.p2_5.index w.tail w.start with
    | none => simp [hh] at success
    | some i =>
      have eq : extra = 2^i := by simpa [hh] using success
      rw [eq]
      exact TrivialChain.force TrivialChain.p2_5.cleanOptions _ TrivialChain.p2_5.indexed w walk hh

def rules (hints : Array Hint) : Rules p2_5 where
  reject m k := hints[k]?.any (rejected m)
  imply m extra k := hints[k]?.any (implied m extra)
  reject_sound m k ok := by
    cases hh : hints[k]? with
    | none => simp [hh] at ok
    | some h => exact rejected_sound m h (by simpa [hh] using ok)
  imply_sound m extra k ok := by
    cases hh : hints[k]? with
    | none => simp [hh] at ok
    | some h => exact implied_sound m extra h (by simpa [hh] using ok)

def rowSum (m : Nat) (r : List Nat) := (r.map fun i => count p2_5 (2^i ||| m)).sum

theorem joinChoice (m i : Nat) (tail : List Nat) (n rest : Nat)
    (next : count p2_5 (2^i ||| m) = n) (endpoints : rowSum m tail = rest) :
    rowSum m (i::tail) = n+rest := by
  change count p2_5 (2^i ||| m) + rowSum m tail = _
  rw [next,endpoints]

theorem joinRow (m : Nat) (r : List Nat) (n : Nat) (hr : r ∈ p2_5.rows)
    (size : rowSum m r = n) : count p2_5 m = n :=
  (split_count p2_5 good_p2_5 m r hr).trans size

#print axioms rules
end Census.TrivialMask.Prefix
