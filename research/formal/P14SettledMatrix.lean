import P14NineBounds
import P14Direct2x413Src67557
import P14Direct3x410Src67557
import P14Direct2x411Src67557
import P14Fiber1410Exact
import GroupedP14I3J413Upper
import GroupedP14I1J413Upper
import GroupedP14I2J410Upper
import GroupedP14I3J411Upper
import GroupedP14I1J411Upper

namespace Census.ArchiveAmbient.Certified.Fibers
open TrivialMask P14DirectSlices P14DirectColumn
attribute [local irreducible] count fullSolutions
set_option exponentiation.threshold 4096

theorem exact_2_413 : cell 2 413 = 16 :=
  Nat.le_antisymm P14Direct2x413Src67557.upper (P14NineBounds.lower (i:=2) (j:=413) (by decide) (by decide))

theorem exact_3_410 : cell 3 410 = 376 :=
  Nat.le_antisymm P14Direct3x410Src67557.upper (P14NineBounds.lower (i:=3) (j:=410) (by decide) (by decide))

theorem exact_2_411 : cell 2 411 = 496 :=
  Nat.le_antisymm P14Direct2x411Src67557.upper (P14NineBounds.lower (i:=2) (j:=411) (by decide) (by decide))

theorem exact_1_410 : cell 1 410 = 1128 :=
  P14Fiber1410.exact_count

theorem exact_3_413 : cell 3 413 = 368 :=
  Nat.le_antisymm GroupedP14I3J413.upper (P14NineBounds.lower (i:=3) (j:=413) (by decide) (by decide))

theorem exact_1_413 : cell 1 413 = 3348 :=
  Nat.le_antisymm GroupedP14I1J413.upper (P14NineBounds.lower (i:=1) (j:=413) (by decide) (by decide))

theorem exact_2_410 : cell 2 410 = 4016 :=
  Nat.le_antisymm GroupedP14I2J410.upper (P14NineBounds.lower (i:=2) (j:=410) (by decide) (by decide))

theorem exact_3_411 : cell 3 411 = 2724 :=
  Nat.le_antisymm GroupedP14I3J411.upper (P14NineBounds.lower (i:=3) (j:=411) (by decide) (by decide))

theorem exact_1_411 : cell 1 411 = 16096 :=
  Nat.le_antisymm GroupedP14I1J411.upper (P14NineBounds.lower (i:=1) (j:=411) (by decide) (by decide))

def settled : List (Nat × Nat) := [(2,413),(3,410),(2,411),(1,410),(3,413),(1,413),(2,410),(3,411),(1,411)]

theorem resolved (e : Nat × Nat) (h : e ∈ settled) : cell e.1 e.2 ≤ proposed e.1 e.2 := by
  simp only [settled,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.le_of_eq exact_2_413
  · exact Nat.le_of_eq exact_3_410
  · exact Nat.le_of_eq exact_2_411
  · exact Nat.le_of_eq exact_1_410
  · exact Nat.le_of_eq exact_3_413
  · exact Nat.le_of_eq exact_1_413
  · exact Nat.le_of_eq exact_2_410
  · exact Nat.le_of_eq exact_3_411
  · exact Nat.le_of_eq exact_1_411

#print axioms exact_2_413
#print axioms exact_3_410
#print axioms exact_2_411
#print axioms exact_1_410
#print axioms exact_3_413
#print axioms exact_1_413
#print axioms exact_2_410
#print axioms exact_3_411
#print axioms exact_1_411
#print axioms resolved
end Census.ArchiveAmbient.Certified.Fibers
