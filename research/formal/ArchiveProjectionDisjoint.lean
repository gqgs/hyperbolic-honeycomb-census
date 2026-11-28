import ArchiveProjectionP05P00Numbers
import ArchiveProjectionP14P10Numbers
import ArchiveProjectionP05Identity
import ArchiveProjectionP14Identity

namespace Census.ArchiveProjection
theorem count_disjoint (l : List Nat) {a b : Nat} (h : a &&& b=0) :
    l.countP (a ||| b).testBit=l.countP a.testBit+l.countP b.testBit := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e := congrArg (fun z : Nat => z.testBit i) h
    simp only [Nat.testBit_and,Nat.zero_testBit] at e
    cases ha : a.testBit i <;> cases hb : b.testBit i <;>
      simp_all [List.countP_cons,Nat.testBit_or] <;> omega

theorem p05_disjoint : P05.liveP00 &&& Identity.P05.selected=0 := by decide +kernel
theorem p14_disjoint : P14.liveP10 &&& Identity.P14.selected=0 := by decide +kernel
theorem p05_total : (List.range 28354).countP (P05.liveP00 ||| Identity.P05.selected).testBit=10066 := by
  rw [count_disjoint _ p05_disjoint,P05.sizeP00,Identity.P05.size]
theorem p14_total : (List.range 29160).countP (P14.liveP10 ||| Identity.P14.selected).testBit=13794 := by
  rw [count_disjoint _ p14_disjoint,P14.sizeP10,Identity.P14.size]
#print axioms p05_total
#print axioms p14_total
end Census.ArchiveProjection
