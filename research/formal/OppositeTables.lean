import OppositeSmall
import OppositeMiddle
import OppositeLarge
import OppositeTrivial

namespace Census.OppositeBalance

/-- Every supplied subgroup problem for the opposite-cap link has an empty
endpoint search, ordered by its table index. -/
theorem all_opposite_empty :
    [p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11, p3_12, p3_13, p3_14, p3_15].map (fun p => (fullSolutions p).length) = List.replicate 16 0 := by
  change [(fullSolutions p3_0).length, (fullSolutions p3_1).length, (fullSolutions p3_2).length, (fullSolutions p3_3).length, (fullSolutions p3_4).length, (fullSolutions p3_5).length, (fullSolutions p3_6).length, (fullSolutions p3_7).length, (fullSolutions p3_8).length, (fullSolutions p3_9).length, (fullSolutions p3_10).length, (fullSolutions p3_11).length, (fullSolutions p3_12).length, (fullSolutions p3_13).length, (fullSolutions p3_14).length, (fullSolutions p3_15).length] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  rw [empty0, empty1, empty2, empty3, empty4, empty5, empty6, empty7, empty8, empty9, empty10, empty11, empty12, empty13, empty14, empty15]

#print axioms all_opposite_empty
end Census.OppositeBalance
