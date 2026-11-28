import TrivialMaskTables

namespace Census.P14DirectQuantities
open TrivialMask
attribute [local irreducible] count fullSolutions

def row21 : List Nat :=
  [24,25,58,59,126,127,156,157,184,185,210,211,234,235,256,257,300,301,318,319,
   336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351]

private theorem sum_erase (f : Nat → Nat) (xs : List Nat) (k : Nat) (hit : k∈xs) :
    (xs.map f).sum = f k + ((xs.erase k).map f).sum := by
  exact ((List.perm_cons_erase hit).map f).sum_nat

private theorem root_sum (p : Problem) (good : Good p) (xs : List Nat) (h : xs∈p.rows) :
    (fullSolutions p).length = (xs.map (fun i => count p (2^i))).sum := by
  have eq := (root p).symm.trans (split_count p good 0 xs h)
  simpa only [Nat.or_zero] using eq

private theorem take_two (f : Nat → Nat) (n : Nat) (xs : List Nat) (a b : Nat)
    (total : n=(xs.map f).sum) (ha : a∈xs) (hb : b∈xs.erase a)
    {x y : Nat} (ax : f a=x) (byv : f b=y) :
    n=(x+y)+(((xs.erase a).erase b).map f).sum := by
  rw [total,sum_erase f xs a ha,sum_erase f (xs.erase a) b hb,ax,byv,Nat.add_assoc]

/-- An unconditional identity for the complete original marked-selector space.
The 34 surviving terms retain only the designated singleton option. -/
theorem full_after_two_of (a : count p1_4 (2^234)=99) (b : count p1_4 (2^342)=27) : (fullSolutions p1_4).length =
    (99+27) + (((row21.erase 234).erase 342).map (fun i => count p1_4 (2^i))).sum :=
  take_two (fun i => count p1_4 (2^i)) ((fullSolutions p1_4).length) row21 234 342
    (root_sum p1_4 good_p1_4 row21 (List.mem_of_getElem? (show p1_4.rows[21]?=some row21 from by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (x:=99) (y:=27) a b

#print axioms full_after_two_of
end Census.P14DirectQuantities
