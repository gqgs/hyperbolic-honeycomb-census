import BitRupTermBlocks
import BitRupShared

namespace Census.P25SharedRup
open BitRup BitRup.Terms

theorem convertPrior (a : Nat → Bool) (code old : Nat → Nat) (hi : Nat)
    (same : ∀ i, base ≤ i → i < hi → code i = old i)
    (oldValid : ∀ i < hi, Sparse.Satisfies a (table old i)) :
    Prior (table code) a hi := by
  intro i bound
  apply (curry_iff _ _).mpr
  by_cases h : i < base
  · simpa only [table, if_pos h] using oldValid i bound
  · simpa only [table, if_neg h, same i (Nat.le_of_not_gt h) bound] using oldValid i bound

#print axioms convertPrior
end Census.P25SharedRup
