import DeadOptionsP25
import DeadOptionsP14
import DeadOptionsP05

namespace Census.DeadOptions
open TrivialMask

theorem disjoint_masks {ds ids : List Nat} (absent : ∀ i ∈ ds, i ∉ ids) :
    mask ds &&& mask ids = 0 := by
  apply Classical.byContradiction
  intro nonzero
  obtain ⟨j,bit⟩ := Nat.exists_testBit_of_ne_zero nonzero
  obtain ⟨ld,li⟩ := Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using bit)
  exact absent j (by simpa using ld) (by simpa using li)

theorem counts : (P25.options.length,P14.options.length,P05.options.length) = (42,44,54) ∧
    P25.options.Nodup ∧ P14.options.Nodup ∧ P05.options.Nodup := by decide +kernel

theorem P25.prune {ids : List Nat} (h : ids ∈ fullSolutions p2_5) :
    mask P25.options &&& mask ids = 0 := disjoint_masks (P25.excluded h)

theorem P14.prune {ids : List Nat} (h : ids ∈ fullSolutions p1_4) :
    mask P14.options &&& mask ids = 0 := disjoint_masks (P14.excluded h)

theorem P05.prune {ids : List Nat} (h : ids ∈ fullSolutions p0_5) :
    mask P05.options &&& mask ids = 0 := disjoint_masks (P05.excluded h)

#print axioms P25.prune
#print axioms P14.prune
#print axioms P05.prune
end Census.DeadOptions
