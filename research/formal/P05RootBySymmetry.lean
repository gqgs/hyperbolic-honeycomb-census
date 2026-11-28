import P05RelabelCounts
import DeadOptionsP05Split

namespace Census.P05Relabel
open TrivialMask

private theorem branch_zero : count p0_5 1=0 := by
  apply zero_of
  intro ids h
  have present := (below_iff _ _).mp h.2 0 (by decide)
  exact DeadOptions.P05.Split.excluded h.1 0 (by decide) (by
    simpa only [bit_mask,decide_eq_true_eq] using present)

private theorem six {p : Problem} (g : Good p) (row : [0,1,2,3,4,5]∈p.rows)
    (zero : count p 1=0) (a : count p (2^5)=count p (2^2))
    (b : count p (2^4)=count p (2^3)) :
    (fullSolutions p).length = count p (2^1) + 2 * count p (2^2) + 2 * count p (2^3) := by
  calc
    (fullSolutions p).length = count p 0 := (root p).symm
    _ = count p 1 + (count p (2^1) + (count p (2^2) +
        (count p (2^3) + (count p (2^4) + (count p (2^5) + 0))))) :=
      by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.or_zero,Nat.pow_zero] using split_count p g 0 _ row
    _ = _ := by rw [zero,a,b]; omega

/-- The six disjoint original branches of row zero reduce to three counts.
Chart zero is impossible and each of the two remaining pairs is equinumerous. -/
theorem raw_decomposition : (fullSolutions p0_5).length =
    count p0_5 (2^1) + 2 * count p0_5 (2^2) + 2 * count p0_5 (2^3) :=
  six good_p0_5 (List.mem_of_getElem? (show p0_5.rows[0]?=some [0,1,2,3,4,5] from
    by decide +kernel)) branch_zero orbit_2_5 orbit_3_4

#print axioms raw_decomposition
end Census.P05Relabel
