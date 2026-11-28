import DeadOptionsCheckpoint
import DeadOptionsP25Expanded

namespace Census.DeadOptions.ExpandedCheckpoint
open TrivialMask

theorem counts :
    (P25.Expanded.allOptions.length,Checkpoint.p14.length,Checkpoint.p05.length) = (63,44,57) ∧
    P25.Expanded.allOptions.Nodup ∧ Checkpoint.p14.Nodup ∧ Checkpoint.p05.Nodup := by decide +kernel

theorem p25_prune {ids : List Nat} (h : ids ∈ fullSolutions p2_5) :
    mask P25.Expanded.allOptions &&& mask ids = 0 := disjoint_masks (P25.Expanded.prune h)

theorem p14_prune {ids : List Nat} (h : ids ∈ fullSolutions p1_4) :
    mask Checkpoint.p14 &&& mask ids = 0 := Checkpoint.p14_prune h

theorem p05_prune {ids : List Nat} (h : ids ∈ fullSolutions p0_5) :
    mask Checkpoint.p05 &&& mask ids = 0 := Checkpoint.p05_prune h

#print axioms p25_prune
#print axioms p14_prune
#print axioms p05_prune
end Census.DeadOptions.ExpandedCheckpoint
