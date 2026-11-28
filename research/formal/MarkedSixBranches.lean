import MarkedNineBranches
import P25SparseOriginal

namespace Census
open TrivialMask
set_option exponentiation.threshold 512

/-- The unrestricted raw marking total on all 35 original tables now
depends only on three one-cap counts and three adjacent-two-cap counts. -/
theorem markedTotal_iff_six : markedTotal=89868 ↔
    (count p0_5 (2^1)≤21406 ∧ count p0_5 (2^2)≤378 ∧ count p0_5 (2^3)≤3096) ∧
    (count p1_4 (2^1)≤21156 ∧ count p1_4 (2^2)≤4528 ∧ count p1_4 (2^3)≤3476) := by
  have done := P25Relabel.raw_iff_three.mp TrivialForest.P25Sparse.original_count
  exact markedTotal_iff_nine.trans
    ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,done⟩⟩

#print axioms markedTotal_iff_six
end Census
