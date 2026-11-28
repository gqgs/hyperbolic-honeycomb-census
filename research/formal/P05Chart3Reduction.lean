import P05Chart3Cut
import P05Chart2Pair
import P05RelabelG2
namespace Census.P05Chart3
open TrivialMask P05UpperRows P05Chart2 EndpointTransport P05Relabel TrivialChain.p0_5
attribute [local irreducible] fullSolutions
set_option Elab.async false
set_option maxRecDepth 12000

private theorem pairSum {n a b c d e f : Nat} (s:n=a+(b+(c+(d+(e+f))))) (A:a=0) (B:d=0) (C:e=0) (D:f=c) : n=b+2*c := by omega
private theorem splitSum {n a b c d e f : Nat} (s:n=a+(b+(c+(d+(e+f))))) (A:a=0) (B:b=0) (C:c=0) (D:e=0) : n=d+f := by omega

private theorem exchange (i j : Nat) (hi : i<p0_5.options.size) (eq : c2.optionAt 10 i=j) :
    N [i,3] ≤ N [j,3] := by
  have bound := compatible2.pair_count_le TrivialChain.p0_5.cleanOptions TrivialChain.p0_5.cleanOptions
    good_p0_5 good_p0_5 i 3 hi (by decide +kernel)
  have root : c2.optionAt 10 3=3 := by decide +kernel
  rw [eq,root] at bound
  exact bound

theorem split_pair : N [3] = N [49,3] + 2*N [50,3] := by
  have q := six [3] 2 48 49 50 51 52 53 (by decide +kernel)
  have a : N [48,3]=0 := dead _ (i:=48) (by decide +kernel) (by decide +kernel)
  have b : N [52,3]=0 := Nat.eq_zero_of_le_zero ((exchange 52 51 (by decide) (by decide +kernel)).trans dead51.le)
  have e : N [53,3]=N [50,3] := Nat.le_antisymm
    (exchange 53 50 (by decide) (by decide +kernel)) (exchange 50 53 (by decide) (by decide +kernel))
  exact pairSum q a dead51 b e

theorem split49 : N [49,3] = N [95,49,3] + N [97,49,3] := by
  have q := six [49,3] 4 50 51 94 95 96 97 (by decide +kernel)
  have a : N [50,49,3]=0 := clash_zero _ 50 49 24 (by decide +kernel)
  have b : N [51,49,3]=0 := clash_zero _ 51 49 24 (by decide +kernel)
  have c : N [94,49,3]=0 := dead _ (i:=94) (by decide +kernel) (by decide +kernel)
  have d : N [96,49,3]=0 :=
    (close_eq _ 52 ⟨2,[3,96,3,49,3],202⟩ (by decide +kernel) (by decide +kernel)).trans
      (clash_zero _ 49 52 24 (by decide +kernel))
  exact splitSum q a b c d

theorem decomposition : N [3] = N [95,49,3] + N [97,49,3] + 2*N [50,3] := split_pair.trans (congrArg (fun n => n+2*N [50,3]) split49)


#print axioms decomposition
end Census.P05Chart3
