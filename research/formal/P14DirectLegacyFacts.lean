import P14Direct2x409Src32768Joined
import P14Direct1x409Src16384Joined
import DirectTreeReuse

namespace Census.P14DirectLegacyFacts
open TrivialChain.p1_4 DirectGeometry BitRup

private theorem from_two : ∀ j < 10127, Valid p1_4 (P14Direct2x409Src32768.db j) :=
  DirectTreeSource.rules cleanOptions indexed P14UpperChunks.original_valid_32768
    (fun j h => Lanes.segment_at _ 10127 j P14Direct2x409Src32768.rulesAtAll h)

private theorem from_one : ∀ j < 10292, Valid p1_4 (P14Direct1x409Src16384.db j) :=
  DirectTreeSource.rules cleanOptions indexed P14UpperChunks.original_valid_16384
    (fun j h => Lanes.segment_at _ 10292 j P14Direct1x409Src16384.rulesAtAll h)

def bank (i : Nat) : Rule :=
  if i < 10127 then P14Direct2x409Src32768.db i else P14Direct1x409Src16384.db (i-10127)

theorem valid (i : Nat) (hi : i < 20419) : Valid p1_4 (bank i) := by
  by_cases low : i < 10127
  · simpa only [bank,if_pos low] using from_two i low
  · simpa only [bank,if_neg low] using from_one (i-10127) (by omega)

#print axioms valid
end Census.P14DirectLegacyFacts
