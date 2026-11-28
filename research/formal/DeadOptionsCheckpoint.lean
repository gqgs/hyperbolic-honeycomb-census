import DeadOptionsSummary
import DeadOptionsP25Split
import DeadOptionsP05Split

namespace Census.DeadOptions.Checkpoint
open TrivialMask

def p25 := P25.options ++ P25.Split.options
def p14 := P14.options
def p05 := P05.options ++ P05.Split.options

theorem counts : (p25.length,p14.length,p05.length) = (43,44,57) ∧
    p25.Nodup ∧ p14.Nodup ∧ p05.Nodup := by decide +kernel

theorem p25_prune {ids : List Nat} (h : ids ∈ fullSolutions p2_5) :
    mask p25 &&& mask ids = 0 := by
  apply disjoint_masks
  intro i hi
  rcases List.mem_append.mp hi with first | split
  · exact P25.excluded h i first
  · exact P25.Split.excluded h i split

theorem p14_prune {ids : List Nat} (h : ids ∈ fullSolutions p1_4) :
    mask p14 &&& mask ids = 0 := disjoint_masks (P14.excluded h)

theorem p05_prune {ids : List Nat} (h : ids ∈ fullSolutions p0_5) :
    mask p05 &&& mask ids = 0 := by
  apply disjoint_masks
  intro i hi
  rcases List.mem_append.mp hi with first | split
  · exact P05.excluded h i first
  · exact P05.Split.excluded h i split

#print axioms p25_prune
#print axioms p14_prune
#print axioms p05_prune
end Census.DeadOptions.Checkpoint
