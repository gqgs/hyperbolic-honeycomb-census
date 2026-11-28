import trivial_search_branch_lower

namespace Census.TrivialPositive
open TrivialMask

theorem singleton_lower {p : Problem} {c : Columns} {width : Nat} (depth i k : Nat)
    (hi : i<p.options.size)
    (sorted : ascending c p.options.size=2^(width-1)-1)
    (accepted : ∀ j<width, ∃ out∈fullSolutions p, (ids p c j).Perm out)
    (pop : packedCount depth width (laneWord c width [i])=k) :
    k ≤ count p (2^i) := by
  have b := packed_branch_lower (p:=p) depth [i]
    (by intro j h; obtain rfl := List.mem_singleton.mp h; exact hi) sorted accepted
  rw [pop] at b
  simpa only [mask,PositiveSearch.optionMask,Nat.or_zero,Nat.zero_or] using b

theorem weighted_three {t a b c x y z : Nat} (sum : t=a+2*b+2*c)
    (one : x≤a) (two : y≤b) (three : z≤c) :
    t=x+2*y+2*z ↔ a≤x ∧ b≤y ∧ c≤z := by omega

theorem unweighted_three {t a b c x y z : Nat} (sum : t=a+b+c)
    (one : x≤a) (two : y≤b) (three : z≤c) :
    t=x+y+z ↔ a≤x ∧ b≤y ∧ c≤z := by omega

#print axioms singleton_lower
end Census.TrivialPositive
