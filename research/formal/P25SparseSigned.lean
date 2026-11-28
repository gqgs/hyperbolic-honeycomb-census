import P25SparseBase
import P25ForestSlimP0785Eq
import P25SharedBank

/-! Transport the absolute signed-clause theorem to the sparse selector tree.
The learned clause mask must agree with the signed facts at their exact IDs. -/
namespace Census.TrivialForest.P25Sparse
open BitRup.Sparse TrivialMask

private theorem word_row (i : Nat) : packed i = bits (P25SharedRup.Bank.row i) :=
  (congrArg (fun c => P25SharedRup.word c i) (funext RawSlim.Eq.code_eq)).trans
    (P25SharedRup.Bank.mask_eq i)

theorem signed_of_bank {limit : Nat} (enough : lastId ≤ limit)
    (bank : ∀ ids ∈ fullSolutions p2_5, ∀ i < limit,
      Satisfies (mask ids).testBit (P25SharedRup.Bank.row i)) : Signed := by
  intro f h ids sol
  have pair : f.id < lastId ∧ packed f.id = bits f.row := by
    simpa only [factMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h
  apply (sat_bits _ _).mp
  rw [← pair.2, word_row]
  exact (sat_bits _ _).mpr (bank ids sol f.id (Nat.lt_of_lt_of_le pair.1 enough))

#print axioms signed_of_bank
end Census.TrivialForest.P25Sparse
