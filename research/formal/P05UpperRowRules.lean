import trivial_search_p0_5
import TrivialMaskTables

namespace Census.P05UpperRows
open TrivialMask PositiveSearch TrivialChain TrivialChain.p0_5

/-- Each force comes from a concrete prefix of an original order-p polygon.
Every selector on the left already contains the resulting closing chart. -/
theorem close_eq (m i : Nat) (w : Witness)
    (ok : verified problem m w = true) (last : index w.tail w.start = some i) :
    count problem m = count problem (m ||| 2^i) :=
  force_count _ m _ (TrivialChain.force cleanOptions index indexed w ok last)

theorem missing_zero (m : Nat) (w : Witness)
    (ok : verified problem m w = true) (last : index w.tail w.start = none) :
    count problem m = 0 :=
  zero_of _ m (TrivialChain.reject cleanOptions index indexed w ok last)

def clashOK (m i j x : Nat) :=
  m.testBit i && m.testBit j && bad problem [i,j] (.clash i j x)

theorem clash_zero (m i j x : Nat) (ok : clashOK m i j x = true) :
    count problem m = 0 := by
  simp only [clashOK,Bool.and_eq_true] at ok
  apply zero_of
  intro ids sub
  have present (k : Nat) (hk : m.testBit k = true) : k ∈ ids := by
    simpa using (below_iff _ _).mp sub.2 k hk
  have illegal := illegal_superset cleanOptions (ids := [i,j]) (out := ids) (by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact present _ ok.1.1
    · exact List.mem_singleton.mp h ▸ present _ ok.1.2) (.clash i j x) ok.2
  have valid := (List.mem_filter.mp sub.1).2
  simp [valid] at illegal

theorem terminal_one (m : Nat) (hits : rowOK problem m = true)
    (accepted : leaf problem m = 1) : count problem m = 1 :=
  (terminal problem good_p0_5 m hits).trans accepted

def rowSum (m : Nat) (r : List Nat) := (r.map (fun i => count problem (2^i ||| m))).sum

theorem plus (m i : Nat) {r : List Nat} {a b : Nat}
    (h : count problem (2^i ||| m)=a) (t : rowSum m r=b) : rowSum m (i::r)=a+b := by
  change count problem (2^i ||| m) + rowSum m r = a+b
  rw [h,t]

theorem row_eq (m j : Nat) (r : List Nat) (n : Nat)
    (actual : problem.rows[j]? = some r) (sum : rowSum m r = n) : count problem m=n :=
  (split_count problem good_p0_5 m r (List.mem_of_getElem? actual)).trans sum

#print axioms close_eq
#print axioms clash_zero
end Census.P05UpperRows
