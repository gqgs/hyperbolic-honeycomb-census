import P05UpperRowRules

namespace Census.P05UpperRows
open TrivialMask

/-- Lift a certified impossible core to any larger seed. This concerns the
original ordered selector list, including any multiplicity. -/
theorem zero_weaken {p : Problem} {core seed : Nat}
    (zero : count p core=0) (includes : below core seed=true) : count p seed=0 := by
  apply zero_of
  intro ids selected
  have no := List.countP_eq_zero.mp zero ids selected.1
  apply no
  exact (below_iff _ _).mpr (fun k hc =>
    (below_iff _ _).mp selected.2 k ((below_iff _ _).mp includes k hc))

/-- A reusable negative core can be derived by resolving a compulsory row.
The supporting seed can omit any premise unused by every branch witness. -/
theorem row_core {p : Problem} (good : Good p) (seed : Nat) (r : List Nat)
    (row : r ∈ p.rows) (child : Nat → Nat)
    (known : ∀ i ∈ r, count p (child i)=0)
    (inside : ∀ i ∈ r, below (child i) (2^i ||| seed)=true) :
    count p seed=0 := by
  rw [split_count p good seed r row]
  have zeros (xs : List Nat) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  suffices h : r.map (fun i => count p (2^i ||| seed)) = r.map (fun _ => 0) by rw [h,zeros]
  apply List.map_congr_left
  intro i hi
  exact zero_weaken (known i hi) (inside i hi)

#print axioms zero_weaken
#print axioms row_core
end Census.P05UpperRows
