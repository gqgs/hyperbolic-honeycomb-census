import P05Chart2Refine

namespace Census.P05Chart3
open TrivialMask P05UpperRows P05Chart2 TrivialChain.p0_5
attribute [local irreducible] fullSolutions
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2048

abbrev N (ids : List Nat) := count p0_5 (mask ids)

private theorem split6' (p : Problem) (good : Good p) (m a b c d e f : Nat)
    (row : [a,b,c,d,e,f]∈p.rows) : count p m =
    count p (2^a ||| m) + (count p (2^b ||| m) + (count p (2^c ||| m) +
    (count p (2^d ||| m) + (count p (2^e ||| m) + count p (2^f ||| m))))) := by
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
    split_count p good m [a,b,c,d,e,f] row

theorem six (s : List Nat) (j a b c d e f : Nat)
    (actual : p0_5.rows[j]?=some [a,b,c,d,e,f]) :
    N s = N (a::s)+(N (b::s)+(N (c::s)+(N (d::s)+(N (e::s)+N (f::s))))) :=
   split6' p0_5 good_p0_5 (mask s) a b c d e f (List.mem_of_getElem? actual)

theorem dead {i : Nat} (s : List Nat) (mem : i∈DeadOptions.P05.options)
    (bit : (mask s).testBit i=true) : N s=0 :=
  absent_zero bit (fun _ h => DeadOptions.P05.excluded h i mem)

private theorem lastSix {x a b c d e f : Nat} (s : x=a+(b+(c+(d+(e+f))))) (A:a=0) (B:b=0) (C:c=0) (D:d=0) (E:e=0) : x=f := by omega
private theorem noneSix {x a b c d e f : Nat} (s : x=a+(b+(c+(d+(e+f))))) (A:a=0) (B:b=0) (C:c=0) (D:d=0) (E:e=0) (F:f=0) : x=0 := by omega

theorem forced351 : N [3]=N [351,3] := by
  have q := six [3] 14 4 5 348 349 350 351 (by decide +kernel)
  have a : N [4,3]=0 := clash_zero _ 3 4 0 (by decide +kernel)
  have b : N [5,3]=0 := clash_zero _ 3 5 0 (by decide +kernel)
  have c : N [348,3]=0 := clash_zero _ 3 348 138 (by decide +kernel)
  have d : N [349,3]=0 := clash_zero _ 3 349 138 (by decide +kernel)
  have e : N [350,3]=0 := absent_zero (i:=350) (by decide +kernel)
    (fun _ h => DeadOptions.P05.Split.excluded h 350 (by decide +kernel))
  exact lastSix q a b c d e

theorem dead51 : N [51,3]=0 := by
  have h : N [51,3]=N [351,51,3] := refine_force (p:=p0_5) (a:=mask [3]) (f:=2^351) forced351 (2^51)
  rw [h]
  have q := six [351,51,3] 17 52 53 96 97 388 389 (by decide +kernel)
  have a : N [52,351,51,3]=0 := clash_zero _ 51 52 24 (by decide +kernel)
  have b : N [53,351,51,3]=0 := clash_zero _ 51 53 24 (by decide +kernel)
  have c : N [96,351,51,3]=0 := clash_zero _ 51 96 46 (by decide +kernel)
  have d : N [97,351,51,3]=0 := clash_zero _ 51 97 46 (by decide +kernel)
  have e : N [388,351,51,3]=0 := dead _ (i:=388) (by decide +kernel) (by decide +kernel)
  have f : N [389,351,51,3]=0 :=
    (close_eq _ 52 ⟨2,[3,389,351,51,3],202⟩ (by decide +kernel) (by decide +kernel)).trans
      (clash_zero _ 51 52 24 (by decide +kernel))
  exact noneSix q a b c d e f


#print axioms dead51
end Census.P05Chart3
