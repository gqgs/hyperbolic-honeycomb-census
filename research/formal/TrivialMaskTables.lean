import TrivialMaskLayout
import Tables

namespace Census.TrivialMask
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def anchors_p0_5 : Nat := 1187958713973198130855018843278391419946852126998628187792256305908607613623344128
private theorem p0_5_r0 : rowBlock p0_5 anchors_p0_5 0 3 = true := by decide +kernel
private theorem p0_5_r3 : rowBlock p0_5 anchors_p0_5 3 3 = true := by decide +kernel
private theorem p0_5_r6 : rowBlock p0_5 anchors_p0_5 6 3 = true := by decide +kernel
private theorem p0_5_r9 : rowBlock p0_5 anchors_p0_5 9 3 = true := by decide +kernel
private theorem p0_5_r12 : rowBlock p0_5 anchors_p0_5 12 3 = true := by decide +kernel
private theorem p0_5_r15 : rowBlock p0_5 anchors_p0_5 15 3 = true := by decide +kernel
private theorem p0_5_r18 : rowBlock p0_5 anchors_p0_5 18 3 = true := by decide +kernel
private theorem p0_5_r21 : rowBlock p0_5 anchors_p0_5 21 3 = true := by decide +kernel
private theorem p0_5_r24 : rowBlock p0_5 anchors_p0_5 24 3 = true := by decide +kernel
private theorem p0_5_r27 : rowBlock p0_5 anchors_p0_5 27 3 = true := by decide +kernel

theorem good_p0_5 : Good p0_5 :=
  good_checked _ anchors_p0_5 (block_join (a := 3) (b := 27) p0_5_r0 (block_join (a := 3) (b := 24) p0_5_r3 (block_join (a := 3) (b := 21) p0_5_r6 (block_join (a := 3) (b := 18) p0_5_r9 (block_join (a := 3) (b := 15) p0_5_r12 (block_join (a := 3) (b := 12) p0_5_r15 (block_join (a := 3) (b := 9) p0_5_r18 (block_join (a := 3) (b := 6) p0_5_r21 (block_join (a := 3) (b := 3) p0_5_r24 p0_5_r27))))))))) (by decide +kernel)
#print axioms good_p0_5

private def anchors_p1_4 : Nat := 1187958713973198130855018840207402312659592584170340640906344452491123435113027584
private theorem p1_4_r0 : rowBlock p1_4 anchors_p1_4 0 3 = true := by decide +kernel
private theorem p1_4_r3 : rowBlock p1_4 anchors_p1_4 3 3 = true := by decide +kernel
private theorem p1_4_r6 : rowBlock p1_4 anchors_p1_4 6 3 = true := by decide +kernel
private theorem p1_4_r9 : rowBlock p1_4 anchors_p1_4 9 3 = true := by decide +kernel
private theorem p1_4_r12 : rowBlock p1_4 anchors_p1_4 12 3 = true := by decide +kernel
private theorem p1_4_r15 : rowBlock p1_4 anchors_p1_4 15 3 = true := by decide +kernel
private theorem p1_4_r18 : rowBlock p1_4 anchors_p1_4 18 3 = true := by decide +kernel
private theorem p1_4_r21 : rowBlock p1_4 anchors_p1_4 21 3 = true := by decide +kernel
private theorem p1_4_r24 : rowBlock p1_4 anchors_p1_4 24 3 = true := by decide +kernel
private theorem p1_4_r27 : rowBlock p1_4 anchors_p1_4 27 3 = true := by decide +kernel

theorem good_p1_4 : Good p1_4 :=
  good_checked _ anchors_p1_4 (block_join (a := 3) (b := 27) p1_4_r0 (block_join (a := 3) (b := 24) p1_4_r3 (block_join (a := 3) (b := 21) p1_4_r6 (block_join (a := 3) (b := 18) p1_4_r9 (block_join (a := 3) (b := 15) p1_4_r12 (block_join (a := 3) (b := 12) p1_4_r15 (block_join (a := 3) (b := 9) p1_4_r18 (block_join (a := 3) (b := 6) p1_4_r21 (block_join (a := 3) (b := 3) p1_4_r24 p1_4_r27))))))))) (by decide +kernel)
#print axioms good_p1_4

private def anchors_p2_5 : Nat := 1195383910020308039114224074949761116127463439867078450929207213796508991416178688
private theorem p2_5_r0 : rowBlock p2_5 anchors_p2_5 0 3 = true := by decide +kernel
private theorem p2_5_r3 : rowBlock p2_5 anchors_p2_5 3 3 = true := by decide +kernel
private theorem p2_5_r6 : rowBlock p2_5 anchors_p2_5 6 3 = true := by decide +kernel
private theorem p2_5_r9 : rowBlock p2_5 anchors_p2_5 9 3 = true := by decide +kernel
private theorem p2_5_r12 : rowBlock p2_5 anchors_p2_5 12 3 = true := by decide +kernel
private theorem p2_5_r15 : rowBlock p2_5 anchors_p2_5 15 3 = true := by decide +kernel
private theorem p2_5_r18 : rowBlock p2_5 anchors_p2_5 18 3 = true := by decide +kernel
private theorem p2_5_r21 : rowBlock p2_5 anchors_p2_5 21 3 = true := by decide +kernel
private theorem p2_5_r24 : rowBlock p2_5 anchors_p2_5 24 3 = true := by decide +kernel
private theorem p2_5_r27 : rowBlock p2_5 anchors_p2_5 27 3 = true := by decide +kernel

theorem good_p2_5 : Good p2_5 :=
  good_checked _ anchors_p2_5 (block_join (a := 3) (b := 27) p2_5_r0 (block_join (a := 3) (b := 24) p2_5_r3 (block_join (a := 3) (b := 21) p2_5_r6 (block_join (a := 3) (b := 18) p2_5_r9 (block_join (a := 3) (b := 15) p2_5_r12 (block_join (a := 3) (b := 12) p2_5_r15 (block_join (a := 3) (b := 9) p2_5_r18 (block_join (a := 3) (b := 6) p2_5_r21 (block_join (a := 3) (b := 3) p2_5_r24 p2_5_r27))))))))) (by decide +kernel)
#print axioms good_p2_5

end Census.TrivialMask
