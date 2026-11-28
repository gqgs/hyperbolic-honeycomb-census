import P05CentralLower
import P05Chart1Reduction
import P05Chart2Joint

namespace Census.P05CentralBounds
open TrivialMask P05Chart3
attribute [local irreducible] count fullSolutions

private theorem weights {a b c d e : Nat} (split : a=b+c+d+3*e) (two : b=378)
    (hc : 3096≤c) (hd : 13840≤d) (he : 1364≤e) :
    (a≤21406 ∧ b≤378 ∧ c≤3096) ↔ c≤3096 ∧ d≤13840 ∧ e≤1364 := by omega

private theorem singleton (i : Nat) : N [i] = count p0_5 (2^i) := by
  simp only [N,mask,PositiveSearch.optionMask,Nat.or_zero]

set_option exponentiation.threshold 4096

private theorem split : N [1] = N [2] + N [3] + N central + 3*N side :=
  @Eq.mp
    (N [1] = N [2] + N [3] + N [1,347,351,49,95,389] + 3*N [1,347,351,51])
    (N [1] = N [2] + N [3] + N central + 3*N side)
    (congrArg₂ (fun c s : List Nat => N [1] = N [2] + N [3] + N c + 3*N s)
      (show [1,347,351,49,95,389] = central from rfl) (show [1,347,351,51] = side from rfl))
    P05Chart1.decomposition

private theorem chart2 : N [2]=378 := (singleton 2).trans P05Chart2.Joint.unrestricted

private theorem chart3 : 3096≤N [3] := by
  rw [singleton]
  exact P05Relabel.branch3

private theorem by_seed :
    (N [1]≤21406 ∧ N [2]≤378 ∧ N [3]≤3096) ↔ N [3]≤3096 ∧ N central≤13840 ∧ N side≤1364 :=
  @weights (N [1]) (N [2]) (N [3]) (N central) (N side) split chart2 chart3 central_lower side_lower

/-- Three original seed multiplicities characterize the complete one-cap table. -/
theorem original_iff : (fullSolutions p0_5).length=28354 ↔
    N [3] ≤ 3096 ∧ N central ≤ 13840 ∧ N side ≤ 1364 := by
  have base := P05Relabel.raw_iff_three
  rw [← singleton 1, ← singleton 2, ← singleton 3] at base
  exact base.trans by_seed

#print axioms original_iff
end Census.P05CentralBounds
