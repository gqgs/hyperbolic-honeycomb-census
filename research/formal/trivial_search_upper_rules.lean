import trivial_search_rectangle
import trivial_search_group_cover

namespace Census.TrivialRectangle
open TrivialMask

theorem fullUpper {p : Problem} (good : Good p) (m : Nat) (rows : rowOK p m=true) :
    count p m ≤ 1 := by
  apply cover_bound good m [m]
  intro ids sub
  simp [TrivialCompact.equality_of_rowOK good sub.1 rows sub.2]

theorem deadUpper {p : Problem} {m : Nat} (bad : Impossible p m) : count p m ≤ 0 :=
  Nat.le_of_eq (zero_of _ _ bad)

theorem extendUpper {p : Problem} {m extra n : Nat} (h : Forces p m extra)
    (after : count p (m ||| extra) ≤ n) : count p m ≤ n :=
  Nat.le_trans (Nat.le_of_eq (force_count _ _ _ h)) after

def upperSum (p : Problem) (m : Nat) (opts : List Nat) :=
  (opts.map (fun i => count p (2^i ||| m))).sum

theorem addUpper {p : Problem} {m i : Nat} {r : List Nat} {a b : Nat}
    (first : count p (2^i ||| m) ≤ a) (rest : upperSum p m r ≤ b) :
    upperSum p m (i::r) ≤ a+b := Nat.add_le_add first rest

theorem endUpper {p : Problem} {m : Nat} : upperSum p m [] ≤ 0 := Nat.le_refl 0

theorem splitUpper {p : Problem} (good : Good p) {m j n : Nat} {r : List Nat}
    (get : p.rows[j]?=some r) (h : upperSum p m r ≤ n) : count p m ≤ n :=
  Nat.le_trans (Nat.le_of_eq (split_count _ good _ _ (List.mem_of_getElem? get))) h

#print axioms fullUpper
#print axioms splitUpper
end Census.TrivialRectangle
