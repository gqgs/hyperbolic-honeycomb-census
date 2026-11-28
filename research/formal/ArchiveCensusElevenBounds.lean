import ArchiveCensusTwoBounds
import P05RootBranches
import P05Chart2Joint
import P14NineBounds

namespace Census.ArchiveAmbient.Certified
open Geometry TrivialMask P14DirectSlices P14DirectColumn

/-- The two outstanding one-cap chart counts and the nine adjacent-cap chart
pairs. Each counts literal raw markings before taking any ambient quotient. -/
def RemainingFiberBounds : Prop :=
  count p0_5 (2^1) ≤ 21406 ∧ count p0_5 (2^3) ≤ 3096 ∧
    ∀ i ∈ first, ∀ j ∈ unrestrictedColumns, cell i j ≤ proposed i j

theorem raw_total_iff_eleven : markedTotal = 89868 ↔ RemainingFiberBounds := by
  rw [total_iff_two_upper]
  constructor
  · rintro ⟨a,b⟩
    have eq := Nat.le_antisymm a TrivialPositiveP05N28354.countLower
    obtain ⟨left,_,right⟩ := P05Relabel.raw_iff_three.mp eq
    exact ⟨left,right,P14NineBounds.upper_iff_nine.mp b⟩
  · rintro ⟨left,right,matrix⟩
    exact ⟨Nat.le_of_eq (P05Relabel.raw_iff_three.mpr
      ⟨left,Nat.le_of_eq P05Chart2.Joint.unrestricted,right⟩),P14NineBounds.upper_iff_nine.mpr matrix⟩

/-- These eleven upper bounds imply the two cardinalities for actual
vertex-transitive tilings under full and orientation-preserving congruence. -/
theorem counts_of_eleven (h : RemainingFiberBounds) : CensusClaim ∧ OrientedCensusClaim :=
  counts_of_raw_upper (Nat.le_of_eq (raw_total_iff_eleven.mpr h))

#print axioms raw_total_iff_eleven
#print axioms counts_of_eleven
end Census.ArchiveAmbient.Certified
