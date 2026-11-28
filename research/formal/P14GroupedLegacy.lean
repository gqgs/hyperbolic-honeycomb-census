import P14DirectFour

namespace Census.P14GroupedLegacy
open DirectGeometry

def bank (j : Nat) : Rule :=
  if j < 20419 then P14DirectLegacyFacts.bank j else P14Direct3x409Src49152.db (j-20419)

theorem sound : ∀ j < 29044, Valid p1_4 (bank j) := by
  intro j hj
  by_cases lo : j < 20419
  · simpa only [bank,if_pos lo] using P14DirectLegacyFacts.valid j lo
  · simpa only [bank,if_neg lo] using P14DirectFour.validRule (j-20419) (by omega)

#print axioms sound
end Census.P14GroupedLegacy
