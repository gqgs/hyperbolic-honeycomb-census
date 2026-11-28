import FullLink
import ThreeCapPositive
import OneCapPositive
import Proper0H2
import Proper1H1
import Proper1H2
import Proper1H3
import Proper2H2
import Conjugate0H3Ordered
import Conjugate0H4Ordered
import Conjugate2H3Ordered
import Conjugate2H4Ordered
import OppositeTables
import EndpointRegister

namespace Census
open EndpointRegister
set_option maxRecDepth 100000
attribute [local irreducible] fullSolutions

def originalMarkedCount (p : Problem) := (fullSolutions p).length

/-- Counts original selector positions separately in each supplied table. -/
def markedTotal := (suppliedTables.map originalMarkedCount).sum

private def first : List Problem := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p1_0,p1_1,p1_2,p1_3,p1_4,p2_0,p2_1,p2_2,p2_3,p2_4,p2_5]
private def opposite : List Problem := [p3_0,p3_1,p3_2,p3_3,p3_4,p3_5,p3_6,p3_7,p3_8,p3_9,p3_10,p3_11,p3_12,p3_13,p3_14,p3_15]
private def values (a b c : Nat) : List Nat := [2,24,20,20,20,a,4,56,52,152,b,2,22,22,22,22,c]

private theorem consCount {p : Problem} {k : Nat} {ps : List Problem} {ks : List Nat}
    (h : originalMarkedCount p = k) (tail : ps.map originalMarkedCount = ks) : (p::ps).map originalMarkedCount = k::ks :=
  congrArg₂ List.cons h tail

private theorem firstCounts : first.map originalMarkedCount = values (originalMarkedCount p0_5) (originalMarkedCount p1_4) (originalMarkedCount p2_5) := by
  refine consCount count0 ?_
  refine consCount OneCapPositive.raw_count ?_
  refine consCount Proper0H2.raw_count ?_
  refine consCount Conjugate0H3Ordered.raw_count ?_
  refine consCount Conjugate0H4Ordered.raw_count ?_
  refine consCount (rfl : originalMarkedCount p0_5 = _) ?_
  refine consCount count1 ?_
  refine consCount Proper1H1.raw_count ?_
  refine consCount Proper1H2.raw_count ?_
  refine consCount Proper1H3.raw_count ?_
  refine consCount (rfl : originalMarkedCount p1_4 = _) ?_
  refine consCount count2 ?_
  refine consCount ThreeCapPositive.raw_count ?_
  refine consCount Proper2H2.raw_count ?_
  refine consCount Conjugate2H3Ordered.raw_count ?_
  refine consCount Conjugate2H4Ordered.raw_count ?_
  refine consCount (rfl : originalMarkedCount p2_5 = _) ?_
  rfl

private theorem appendCounts {ps qs : List Problem} {a b : List Nat}
    (h : ps.map originalMarkedCount = a) (k : qs.map originalMarkedCount = b) : (ps++qs).map originalMarkedCount = a++b :=
  (List.map_append ..).trans (congrArg₂ List.append h k)

private theorem counts : suppliedTables.map originalMarkedCount =
    (values (originalMarkedCount p0_5) (originalMarkedCount p1_4) (originalMarkedCount p2_5) ++ List.replicate 16 0) ++ [1,1] :=
  appendCounts (ps := first++opposite) (qs := [p4_0,p5_0])
    (appendCounts firstCounts OppositeBalance.all_opposite_empty)
    (consCount count4 (consCount count5 rfl))

private theorem sum_values (a b c : Nat) :
    ((values a b c ++ List.replicate 16 0) ++ [1,1]).sum = 442+a+b+c := by
  simp only [List.sum_append, values, List.sum_cons, List.sum_nil]
  rw [show (List.replicate 16 (0 : Nat)).sum=0 from rfl]
  omega

private theorem combine (rows : List Nat) (a b c : Nat)
    (h : rows = (values a b c ++ List.replicate 16 0) ++ [1,1]) :
    rows.sum = 442+a+b+c := by
  rw [h]
  exact sum_values a b c

theorem markedTotal_decomposition : markedTotal = 442 + originalMarkedCount p0_5 + originalMarkedCount p1_4 + originalMarkedCount p2_5 :=
  combine (suppliedTables.map originalMarkedCount) (originalMarkedCount p0_5) (originalMarkedCount p1_4) (originalMarkedCount p2_5) counts

#print axioms markedTotal_decomposition
end Census
