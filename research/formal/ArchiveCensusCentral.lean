import ArchiveCensusTwoBounds
import P05CentralBounds

namespace Census.ArchiveAmbient.Certified.Central
open Geometry TrivialMask P05Chart3 P05CentralBounds
attribute [local irreducible] fullSolutions count markedTotal

def OneCapUpper : Prop := N [3] ≤ 3096 ∧ N central ≤ 13840 ∧ N side ≤ 1364

theorem one_cap_iff : (fullSolutions p0_5).length ≤ 28354 ↔ OneCapUpper :=
  ⟨fun h => original_iff.mp (Nat.le_antisymm h TrivialPositiveP05N28354.countLower),
   fun h => Nat.le_of_eq (original_iff.mpr h)⟩

theorem raw_iff (adjacent : (fullSolutions p1_4).length ≤ 29160) :
    markedTotal = 89868 ↔ OneCapUpper :=
  total_iff_two_upper.trans
    ⟨fun h => one_cap_iff.mp h.1, fun h => ⟨one_cap_iff.mpr h, adjacent⟩⟩

theorem counts (adjacent : (fullSolutions p1_4).length ≤ 29160) (one : OneCapUpper) :
    CensusClaim ∧ OrientedCensusClaim :=
  counts_of_two_upper (one_cap_iff.mpr one) adjacent

#print axioms raw_iff
#print axioms counts
end Census.ArchiveAmbient.Certified.Central
