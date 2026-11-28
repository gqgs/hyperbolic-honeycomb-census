import ArchiveCensusPositiveBanks
import ArchiveOrbitP05TerminalGeometry
import ArchiveOrbitP14TerminalGeometry

namespace Census.ArchiveAmbient.Certified
open Geometry

/-- Every member of each complete literal positive column bank is assigned to
a named model, for every original assembly and base flag realizing its mask. -/
theorem positive_banks :
    BankCovered p0_5 TrivialPositiveP05N28354.columns 28354 ∧
    BankCovered p1_4 TrivialPositiveP14N29160.columns 29160 :=
  ⟨ArchiveProjection.Routing.P05.Proper.covered,ArchiveProjection.Routing.P14.Proper.covered⟩

theorem total_iff_two_upper : markedTotal = 89868 ↔
    (fullSolutions p0_5).length ≤ 28354 ∧ (fullSolutions p1_4).length ≤ 29160 :=
  markedTotal_exact_iff.trans ⟨fun h => ⟨h.1,h.2.1⟩,
    fun h => ⟨h.1,h.2,Nat.le_of_eq TrivialForest.P25Sparse.original_count⟩⟩

/-- Only two original unblocked arithmetic upper bounds remain on this
sufficient proof route to the two unmarked geometric cardinalities. -/
theorem counts_of_two_upper (a : (fullSolutions p0_5).length ≤ 28354)
    (b : (fullSolutions p1_4).length ≤ 29160) : CensusClaim ∧ OrientedCensusClaim :=
  counts_of_bounds_and_banks a b positive_banks.1 positive_banks.2

theorem counts_of_raw_upper (cap : markedTotal ≤ 89868) : CensusClaim ∧ OrientedCensusClaim :=
  counts_of_marked_total (Nat.le_antisymm cap markedTotal_lower) positive_banks.1 positive_banks.2

/-- Failure of either unrestricted geometric count would force a strict
excess in the number of original raw selectors over the 89,868 positives. -/
theorem extra_raw_of_failed_count (h : ¬CensusClaim ∨ ¬OrientedCensusClaim) : 89868 < markedTotal := by
  apply Nat.lt_of_not_ge
  intro upper
  exact h.elim (fun bad => bad (counts_of_raw_upper upper).1) (fun bad => bad (counts_of_raw_upper upper).2)

#print axioms positive_banks
#print axioms total_iff_two_upper
#print axioms counts_of_two_upper
#print axioms counts_of_raw_upper
#print axioms extra_raw_of_failed_count
end Census.ArchiveAmbient.Certified
