import DeadOptionsP05Split
import P05UpperReuse

namespace Census.P05Chart2
open TrivialMask P05UpperRows
attribute [local irreducible] fullSolutions
set_option maxRecDepth 12000
set_option Elab.async false

theorem absent_zero {p : Problem} {m i : Nat} (bit : m.testBit i=true)
    (dead : ∀ ids ∈ fullSolutions p, i ∉ ids) : count p m=0 := by
  apply zero_of
  intro ids h
  have present := (below_iff _ _).mp h.2 i bit
  exact dead ids h.1 (by simpa only [bit_mask,decide_eq_true_eq] using present)

private theorem split6 (p : Problem) (good : Good p) (m a b c d e f : Nat)
    (row : [a,b,c,d,e,f]∈p.rows) : count p m =
    count p (2^a ||| m) + (count p (2^b ||| m) + (count p (2^c ||| m) +
    (count p (2^d ||| m) + (count p (2^e ||| m) + count p (2^f ||| m))))) := by
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
    split_count p good m _ row

private theorem last6 {m a b c d e f : Nat} (split : m=a+(b+(c+(d+(e+f)))))
    (ha : a=0) (hb : b=0) (hc : c=0) (hd : d=0) (he : e=0) : m=f := by omega

/-- Chart 351 is compulsory in every original chart-2 completion. -/
theorem forced351 : count p0_5 (2^2)=count p0_5 (2^351 ||| 2^2) :=
  last6 (split6 _ good_p0_5 (2^2) 4 5 348 349 350 351 (List.mem_of_getElem?
    (show p0_5.rows[14]? = some [4,5,348,349,350,351] from by decide +kernel)))
    (clash_zero _ 2 4 0 (by decide +kernel)) (clash_zero _ 2 5 0 (by decide +kernel))
    (clash_zero _ 2 348 138 (by decide +kernel)) (clash_zero _ 2 349 138 (by decide +kernel))
    (absent_zero (i:=350) (by decide +kernel) (fun _ h => DeadOptions.P05.Split.excluded h 350 (by decide +kernel)))

private theorem firstZero {m a b : Nat} (split : m=a+b) (ha : a=0) : m=b := by omega

theorem rowTwo : count p0_5 (2^2) =
    count p0_5 (2^49 ||| 2^2) + (count p0_5 (2^50 ||| 2^2) +
    (count p0_5 (2^51 ||| 2^2) + (count p0_5 (2^52 ||| 2^2) + count p0_5 (2^53 ||| 2^2)))) :=
  firstZero (split6 _ good_p0_5 _ 48 49 50 51 52 53 (List.mem_of_getElem?
    (show p0_5.rows[2]? = some [48,49,50,51,52,53] from by decide +kernel)))
    (absent_zero (i:=48) (by decide +kernel) (fun _ h => DeadOptions.P05.excludes48 h))

#print axioms forced351
#print axioms rowTwo
end Census.P05Chart2
