import MarkedTotal
import TrivialPositiveP05N28354Positive
import TrivialPositiveP14N29160Positive
import TrivialPositiveP25N31912Positive

namespace Census

private theorem numerical (total a b c : Nat) (h : total = 442+a+b+c)
    (ha : 28354 ≤ a) (hb : 29160 ≤ b) (hc : 31912 ≤ c) :
    89868 ≤ total ∧ (total = 89868 ↔ a ≤ 28354 ∧ b ≤ 29160 ∧ c ≤ 31912) := by omega

private theorem bounds :
    89868 ≤ markedTotal ∧ (markedTotal = 89868 ↔
      originalMarkedCount p0_5 ≤ 28354 ∧ originalMarkedCount p1_4 ≤ 29160 ∧
      originalMarkedCount p2_5 ≤ 31912) :=
  numerical markedTotal (originalMarkedCount p0_5) (originalMarkedCount p1_4)
    (originalMarkedCount p2_5) markedTotal_decomposition TrivialPositiveP05N28354.countLower
    TrivialPositiveP14N29160.countLower TrivialPositiveP25N31912.countLower

/-- Includes distinct original markings that develop to congruent tilings. -/
theorem markedTotal_lower : 89868 ≤ markedTotal := bounds.1

theorem markedTotal_exact_iff : markedTotal = 89868 ↔
    originalMarkedCount p0_5 ≤ 28354 ∧ originalMarkedCount p1_4 ≤ 29160 ∧
    originalMarkedCount p2_5 ≤ 31912 := bounds.2

#print axioms markedTotal_lower
#print axioms markedTotal_exact_iff
end Census
