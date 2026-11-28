import OneCapData
import OneCapResidueSampleChecks.B0
import OneCapResidueSampleChecks.B1
import OneCapResidueSampleChecks.B2
import OneCapResidueSampleChecks.B3
import OneCapResidueSampleChecks.B4
import OneCapResidueSampleChecks.B5

/-! Complete separation and gallery paths in the sampled 24-flag vertex residue. -/
namespace Census.OneCap.ResidueSample
open Projective ResidueData
set_option maxRecDepth 100000

def raw (a : LocalRow) (j k : Fin 4) : Int :=
  ∑ h, frameMat (frame (embed a)) k h * OneCap.corners (state (embed a)) j h
def evalAt (l p : Fin 4 → Int) : Int := ∑ h, l h * p h

private theorem original_columns : ∀ q j h, prototypeCorner q j h = OneCap.corners q j h := by decide +kernel
private theorem raw_eq (a : LocalRow) (j k : Fin 4) : raw a j k = rawFour a j k := by
  simp only [raw,rawFour,fourSum,Fin.sum_univ_four,original_columns]
private theorem eval_eq (l p : Fin 4 → Int) : evalAt l p = evalFour l p := by
  simp only [evalAt,evalFour,fourSum,Fin.sum_univ_four]

theorem columns (a : LocalRow) : ∀ j, 0 < factor a j ∧ 0 < coordinate a j 3 ∧
    ∀ h, raw a j h = factor a j * coordinate a j h := by
  simp only [raw_eq]
  fin_cases a
  · exact col0
  · exact col1
  · exact col2
  · exact col3
  · exact col4
  · exact col5
  · exact col6
  · exact col7
  · exact col8
  · exact col9
  · exact col10
  · exact col11
  · exact col12
  · exact col13
  · exact col14
  · exact col15
  · exact col16
  · exact col17
  · exact col18
  · exact col19
  · exact col20
  · exact col21
  · exact col22
  · exact col23

theorem sample_pass (a : LocalRow) : (List.finRange 24).all (PairOK a) = true := by
  fin_cases a
  · exact pairs0
  · exact pairs1
  · exact pairs2
  · exact pairs3
  · exact pairs4
  · exact pairs5
  · exact pairs6
  · exact pairs7
  · exact pairs8
  · exact pairs9
  · exact pairs10
  · exact pairs11
  · exact pairs12
  · exact pairs13
  · exact pairs14
  · exact pairs15
  · exact pairs16
  · exact pairs17
  · exact pairs18
  · exact pairs19
  · exact pairs20
  · exact pairs21
  · exact pairs22
  · exact pairs23

theorem pair_geometry (a b : LocalRow) :
    (word a b).foldl nextRow (embed a) = embed b ∧ (∀ r ∈ word a b, ¬ common a b r) ∧
      ∀ j : Fin 4, if common a b j then
          (∀ h, coordinate a j h = coordinate b j h) ∧ evalAt (normal a b) (coordinate a j) = 0
        else 0 < evalAt (normal a b) (coordinate a j) ∧ evalAt (normal a b) (coordinate b j) < 0 := by
  simp only [eval_eq]
  exact of_decide_eq_true (List.all_eq_true.mp (sample_pass a) b (List.mem_finRange b))

#print axioms columns
#print axioms pair_geometry
end Census.OneCap.ResidueSample
