import TrivialPositiveFast

namespace Census.TrivialPositive
open EndpointPartition PositiveSearch
set_option maxHeartbeats 200000

/-- Digit planes are indexed by digit, polygon step count, and flag, in
that order. The two boundary layers are the starting flag itself. -/
abbrev Planes := Nat → Nat → Nat → Nat

def plane (p : Problem) (a : Planes) (live bit depth x : Nat) :=
  if depth == 0 || depth == slot p.orders x then (if x.testBit bit then live else 0)
  else a bit depth x

def lengthsMatch (p : Problem) (g : Graph) (x : Nat) :=
  (edges g x).all (fun u => slot p.orders x == slot p.orders u.2)

def planeStep (p : Problem) (g : Graph) (c : Columns) (a : Planes)
    (live bit depth x : Nat) :=
  let val := plane p a live bit (depth+1) x
  (edges g x).all fun u =>
    (val &&& col c u.1) == (plane p a live bit depth u.2 &&& col c u.1)

def planeRow (p : Problem) (g : Graph) (c : Columns) (a : Planes)
    (live digits x : Nat) :=
  (List.range digits).all fun bit =>
    (List.range (slot p.orders x)).all fun k => planeStep p g c a live bit k x

theorem planes_close {p : Problem} {g : Graph} {c : Columns} {a : Planes}
    {live j digits : Nat} (limit : p.n ≤ 2^digits)
    (orders : ∀ x < p.n, lengthsMatch p g x = true)
    (tests : ∀ x < p.n, planeRow p g c a live digits x = true)
    (record : live.testBit j = true) (e : Nat) (tr : Tracks p g c j e)
    (start : Nat) (hs : start < p.n) : walk p e (slot p.orders start) start = start := by
  have travels (bit : Nat) (hb : bit < digits) (k x : Nat) (hx : x < p.n)
      (hk : k ≤ slot p.orders x) :
      walk p e k x < p.n ∧ (walk p e k x).testBit bit = (plane p a live bit k x).testBit j := by
    induction k generalizing x with
    | zero =>
      refine ⟨hx,?_⟩
      cases b : x.testBit bit <;> simp [plane,b,walk,record]
    | succ k ih =>
      obtain ⟨u,hu,selected,moved,inside⟩ := tr x hx
      have same := beq_iff_eq.mp (List.all_eq_true.mp (orders x hx) u hu)
      have h := List.all_eq_true.mp (List.all_eq_true.mp (tests x hx) bit (List.mem_range.mpr hb))
        k (List.mem_range.mpr (by omega))
      have eq := beq_iff_eq.mp (List.all_eq_true.mp h u hu)
      have digit := congrArg (fun v : Nat => v.testBit j) eq
      simp only [Nat.testBit_and,show (col c u.1).testBit j = true from selected,Bool.and_true] at digit
      obtain ⟨next,rep⟩ := ih u.2 inside (by omega)
      simpa [walk,moved] using And.intro next (rep.trans digit.symm)
  have bound (k x : Nat) (hx : x < p.n) : walk p e k x < p.n := by
    induction k generalizing x with
    | zero => exact hx
    | succ k ih =>
      obtain ⟨u,_,_,eq,hu⟩ := tr x hx
      simpa [walk,eq] using ih u.2 hu
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases h : b < digits
  · have hr := (travels b h (slot p.orders start) start hs (Nat.le_refl _)).2
    cases bit : start.testBit b <;> simpa [plane,bit,record] using hr
  · have cutoff : p.n ≤ 2^b := Nat.le_trans limit (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound _ _ hs) cutoff),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs cutoff)]

theorem planeSolution {p : Problem} {g : Graph} {c : Columns} {a : Planes}
    {live j digits : Nat} (layout : Layout p) (cleanOk : clean p = true)
    (domains : domainsOK p = true) (graph : ∀ x < p.n, graphRow p g x = true)
    (cover : ∀ x < p.n, coverRow c g live x = true) (limit : p.n ≤ 2^digits)
    (orders : ∀ x < p.n, lengthsMatch p g x = true)
    (tests : ∀ x < p.n, planeRow p g c a live digits x = true)
    (record : live.testBit j = true) :
    ∃ out ∈ fullSolutions p, (ids p c j).Perm out :=
  fullSolutionBy layout cleanOk domains graph cover (planes_close limit orders tests record) record

#print axioms planeSolution
end Census.TrivialPositive
