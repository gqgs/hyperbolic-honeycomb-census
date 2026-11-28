import BitRupAbsolute
import P14UpperOriginalData

namespace Census.P14Absolute
open BitRup TrivialMask TrivialUpperTree

abbrev first : Nat := 67557

/-- The signed table keeps the input IDs and then appends the learned rows. -/
def row (learned : Nat → Nat) (i : Nat) : List Nat :=
  if i < first then P14UpperChunks.original i else P25UpperChunks.decode (learned (i - first))

def step (learned units conflicts : Nat → Nat) (i : Nat) : Bool :=
  Flat.valid (fun j => mask (row learned j)) i
    (P25UpperChunks.proof (units (i - first), conflicts (i - first)))

private theorem aligned (xs : List Nat) : mask xs = Sparse.bits xs := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [bit_mask, decide_eq_true_eq, Sparse.bit_mem]

/-- Reuse unblocked original source truth for each full selector. Every unit and
conflict is validated with its absolute preceding row ID. -/
theorem extend {p : Problem} (learned units conflicts : Nat → Nat) (count : Nat)
    (initial : Universal p P14UpperChunks.original first)
    (verified : Lanes.segment (step learned units conflicts) first count = true) :
    Universal p (row learned) (first + count) := by
  apply Flat.replay (fun j => mask (row learned j))
    (fun i => P25UpperChunks.proof (units (i-first), conflicts (i-first)))
    (fun i _ => aligned _) (first := first)
  · intro ids sol i hi
    simpa only [row, if_pos hi] using initial ids sol i hi
  · intro i lo hi
    exact P25UpperChunks.checkedAt _ first count i lo hi verified

#print axioms extend
end Census.P14Absolute
