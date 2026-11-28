import P05Chart3Cut
import P25SeedTransport
import P05RelabelG2
import P05RelabelCounts

namespace Census.P05Chart1
open TrivialMask P05UpperRows P05Chart2 TrivialChain.p0_5
open P05Chart3 (N six dead)
open EndpointTransport P05Relabel
attribute [local irreducible] fullSolutions
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private theorem sum1 {x a b c d e f : Nat} (u : x=a+(b+(c+(d+(e+f))))) (za : a=0) (zb : b=0) (zc : c=0) : x=d+e+f := by omega
private theorem sum2 {x a b c d e f : Nat} (u : x=a+(b+(c+(d+(e+f))))) (za : a=0) (zb : b=0) (zc : c=0) (zd : d=0) (ze : e=0) : x=f := by omega
private theorem sum3 {x a b c d e f : Nat} (u : x=a+(b+(c+(d+(e+f))))) (za : a=0) (zc : c=0) (zd : d=0) (ze : e=0) (zf : f=0) : x=b := by omega
private theorem sum4 {x a b c d e f : Nat} (u : x=a+(b+(c+(d+(e+f))))) (za : a=0) (zc : c=0) (zd : d=0) (ze : e=0) (zf : f=0) : x=b := by omega
private theorem sum5 {x a b c d e f : Nat} (u : x=a+(b+(c+(d+(e+f))))) (za : a=0) (zc : c=0) (zf : f=0) : x=b+d+e := by omega
private theorem sum6 {x a b c d e f : Nat} (u : x=a+(b+(c+(d+(e+f))))) (za : a=0) (zb : b=0) (zc : c=0) (ze : e=0) : x=d+f := by omega
private theorem sum7 {x a b c d e f : Nat} (u : x=a+(b+(c+(d+(e+f))))) (za : a=0) (zb : b=0) (zc : c=0) (zd : d=0) (ze : e=0) : x=f := by omega
private theorem sum8 {x a b c d e f : Nat} (u : x=a+(b+(c+(d+(e+f))))) (za : a=0) (zc : c=0) (zd : d=0) (ze : e=0) (zf : f=0) : x=b := by omega

/-- The two directions keep original ordered-selector multiplicities. -/
private theorem swapCount {c : Code} (h : WideCompatible p0_5 p0_5 c 10)
    (a b : List Nat)
    (ha : mask (a.map (c.optionAt 10))=mask b) (hb : mask (b.map (c.optionAt 10))=mask a) :
    N a=N b := by
  have le (x y : List Nat)
      (eq : mask (x.map (c.optionAt 10))=mask y) : N x ≤ N y := by
    have z := h.seed_count_le cleanOptions cleanOptions good_p0_5 good_p0_5.toLayout x
    rw [eq] at z
    exact z
  exact Nat.le_antisymm (le a b ha) (le b a hb)

private theorem swap50 : N [50,351,347,1]=N [53,351,347,1] :=
  swapCount compatible2 _ _ (by decide +kernel) (by decide +kernel)

private theorem swap53 : N [53,351,347,1]=N [96,351,347,1] :=
  swapCount compatible1 _ _ (by decide +kernel) (by decide +kernel)

private theorem swap51 : N [51,351,347,1]=N [52,351,347,1] :=
  swapCount compatible2 _ _ (by decide +kernel) (by decide +kernel)

private theorem swap52 : N [52,351,347,1]=N [97,351,347,1] :=
  swapCount compatible1 _ _ (by decide +kernel) (by decide +kernel)

private theorem nil53 (nil50 : N [50,351,347,1]=0) : N [53,351,347,1]=0 := swap50.symm.trans nil50
private theorem nil96 (nil50 : N [50,351,347,1]=0) : N [96,351,347,1]=0 := swap53.symm.trans (nil53 nil50)

private theorem initial : N [1] = N [347,1] + N [348,1] + N [349,1] := by
  have split := six [1] 13 2 3 346 347 348 349 (by decide +kernel)
  have z2 : N [2,1]=0 := clash_zero _ 2 1 0 (by decide +kernel)
  have z3 : N [3,1]=0 := clash_zero _ 3 1 0 (by decide +kernel)
  have z346 : N [346,1]=0 := absent_zero (i:=346) (by decide +kernel)
    (fun _ h => DeadOptions.P05.Split.excluded h 346 (by decide +kernel))
  exact sum1 split z2 z3 z346

private theorem center : N [347,1] = N [351,347,1] := by
  have split := six [347,1] 14 4 5 348 349 350 351 (by decide +kernel)
  have z4 : N [4,347,1]=0 := clash_zero _ 4 1 0 (by decide +kernel)
  have z5 : N [5,347,1]=0 := clash_zero _ 5 1 0 (by decide +kernel)
  have z348 : N [348,347,1]=0 := clash_zero _ 348 347 138 (by decide +kernel)
  have z349 : N [349,347,1]=0 := clash_zero _ 349 347 138 (by decide +kernel)
  have z350 : N [350,347,1]=0 := absent_zero (i:=350) (by decide +kernel)
    (fun _ h => DeadOptions.P05.Split.excluded h 350 (by decide +kernel))
  exact sum2 split z4 z5 z348 z349 z350

private theorem off2 : N [348] = N [1,348] := by
  have split := six [348] 0 0 1 2 3 4 5 (by decide +kernel)
  have z0 : N [0,348]=0 := absent_zero (i:=0) (by decide +kernel)
    (fun _ h => DeadOptions.P05.Split.excluded h 0 (by decide +kernel))
  have z2 : N [2,348]=0 := clash_zero _ 2 348 138 (by decide +kernel)
  have z3 : N [3,348]=0 := clash_zero _ 3 348 138 (by decide +kernel)
  have z4 : N [4,348]=0 := clash_zero _ 4 348 152 (by decide +kernel)
  have z5 : N [5,348]=0 := clash_zero _ 5 348 152 (by decide +kernel)
  exact sum3 split z0 z2 z3 z4 z5

private theorem off3 : N [349] = N [1,349] := by
  have split := six [349] 0 0 1 2 3 4 5 (by decide +kernel)
  have z0 : N [0,349]=0 := absent_zero (i:=0) (by decide +kernel)
    (fun _ h => DeadOptions.P05.Split.excluded h 0 (by decide +kernel))
  have z2 : N [2,349]=0 := clash_zero _ 2 349 138 (by decide +kernel)
  have z3 : N [3,349]=0 := clash_zero _ 3 349 138 (by decide +kernel)
  have z4 : N [4,349]=0 := clash_zero _ 4 349 152 (by decide +kernel)
  have z5 : N [5,349]=0 := clash_zero _ 5 349 152 (by decide +kernel)
  exact sum4 split z0 z2 z3 z4 z5

private theorem adjacent (nil50 : N [50,351,347,1]=0) : N [351,347,1] = N [49,351,347,1] + N [51,351,347,1] + N [52,351,347,1] := by
  have split := six [351,347,1] 2 48 49 50 51 52 53 (by decide +kernel)
  have z48 : N [48,351,347,1]=0 := dead _ (i:=48) (by decide +kernel) (by decide +kernel)
  have z50 : N [50,351,347,1]=0 := zero_weaken nil50 (by decide +kernel)
  have z53 : N [53,351,347,1]=0 := zero_weaken (nil53 nil50) (by decide +kernel)
  exact sum5 split z48 z50 z53

private theorem pairDiag (nil50 : N [50,351,347,1]=0) : N [49,351,347,1] = N [95,49,351,347,1] + N [97,49,351,347,1] := by
  have split := six [49,351,347,1] 4 50 51 94 95 96 97 (by decide +kernel)
  have z50 : N [50,49,351,347,1]=0 := clash_zero _ 50 49 24 (by decide +kernel)
  have z51 : N [51,49,351,347,1]=0 := clash_zero _ 51 49 24 (by decide +kernel)
  have z94 : N [94,49,351,347,1]=0 := dead _ (i:=94) (by decide +kernel) (by decide +kernel)
  have z96 : N [96,49,351,347,1]=0 := zero_weaken (nil96 nil50) (by decide +kernel)
  exact sum6 split z50 z51 z94 z96

private theorem allDiag : N [95,49,351,347,1] = N [389,95,49,351,347,1] := by
  have split := six [95,49,351,347,1] 17 52 53 96 97 388 389 (by decide +kernel)
  have z52 : N [52,95,49,351,347,1]=0 := clash_zero _ 52 49 24 (by decide +kernel)
  have z53 : N [53,95,49,351,347,1]=0 := clash_zero _ 53 49 24 (by decide +kernel)
  have z96 : N [96,95,49,351,347,1]=0 := clash_zero _ 96 95 46 (by decide +kernel)
  have z97 : N [97,95,49,351,347,1]=0 := clash_zero _ 97 95 46 (by decide +kernel)
  have z388 : N [388,95,49,351,347,1]=0 := dead _ (i:=388) (by decide +kernel) (by decide +kernel)
  exact sum7 split z52 z53 z96 z97 z388

private theorem cross97 : N [97,351,347,1] = N [49,97,351,347,1] := by
  have split := six [97,351,347,1] 2 48 49 50 51 52 53 (by decide +kernel)
  have z48 : N [48,97,351,347,1]=0 := dead _ (i:=48) (by decide +kernel) (by decide +kernel)
  have z50 : N [50,97,351,347,1]=0 := clash_zero _ 50 97 46 (by decide +kernel)
  have z51 : N [51,97,351,347,1]=0 := clash_zero _ 51 97 46 (by decide +kernel)
  have z52 : N [52,97,351,347,1]=0 := clash_zero _ 52 97 198 (by decide +kernel)
  have z53 : N [53,97,351,347,1]=0 := clash_zero _ 53 97 198 (by decide +kernel)
  exact sum8 split z48 z50 z51 z52 z53

/-- Two six-chart tripods exhaust the distinguished chart-1 branch.
The last two summands refer to the six diagonal choices and one off-diagonal choice. -/
theorem decomposition_of_zero (nil50 : N [50,351,347,1]=0) : N [1] = N [2] + N [3] + N [1,347,351,49,95,389] + 3*N [1,347,351,51] := by
  have a : N [348,1]=N [2] := off2.symm.trans orbit_2_348
  have b : N [349,1]=N [3] := off3.symm.trans orbit_3_349
  have k : N [97,49,351,347,1]=N [49,97,351,347,1] := rfl
  have d : N [389,95,49,351,347,1]=N [1,347,351,49,95,389] := rfl
  have t : N [51,351,347,1]=N [1,347,351,51] := rfl
  have bound {i c m n x y j h l g e v z w t : Nat} (hi : i=c+m+n) (hc : c=x) (hm : m=j) (hn : n=h)
      (hx : x=y+l+g) (hy : y=e+v) (he : e=z) (hv : v=w) (hw : g=w) (hl : l=g) (ht : l=t) :
      i=j+h+z+3*t := by omega
  exact bound initial center a b (adjacent nil50) (pairDiag nil50) (allDiag.trans d)
    (k.trans cross97.symm) swap52 swap51 t

#print axioms decomposition_of_zero
end Census.P05Chart1
