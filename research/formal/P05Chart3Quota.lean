import P05Chart3Quota95
import P05Chart3Quota97

namespace Census.P05Chart3.Frontier
set_option Elab.async false
set_option maxRecDepth 12000
attribute [local irreducible] fullSolutions

/-- Each quota fits the eight-bit field of the geometric DAG format. The 100
quota counts twice in the original row decomposition. -/
theorem upper_iff_127 : N [3] ≤ 3096 ↔
    (∀ t∈leaves [95,49,3], N t ≤ lowerCount t) ∧
    (∀ t∈leaves [97,49,3], N t ≤ lowerCount t) ∧ N [50,3]≤100 := by
  have a := refine total95 (by decide +kernel)
  have b := refine total97 (by decide +kernel)
  exact upper_iff.trans (and_congr a (and_congr_left' b))

theorem lengths : (leaves [95,49,3]).length=63 ∧ (leaves [97,49,3]).length=63 := by decide +kernel

theorem positive_quotas :
    ((caps95.filter (fun k => 0<k)).length,(caps97.filter (fun k => 0<k)).length)=(42,31) := by decide +kernel

#print axioms upper_iff_127
end Census.P05Chart3.Frontier
