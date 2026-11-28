import P14SettledMatrix

namespace Census.P14OriginalCount
open TrivialMask P14DirectSlices P14DirectColumn ArchiveAmbient.Certified.Fibers
attribute [local irreducible] count fullSolutions

private theorem all_pairs :
    first.all (fun i => unrestrictedColumns.all (fun j => decide ((i,j) ∈ settled))) = true := by
  decide +kernel

/-- Every original unblocked adjacent-two-cap marking belongs to the counted table. -/
theorem exact_count : (fullSolutions p1_4).length = 29160 := by
  apply Nat.le_antisymm _ TrivialPositiveP14N29160.countLower
  apply P14NineBounds.upper_iff_nine.mpr
  intro i hi j hj
  exact resolved (i,j) (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all_pairs i hi) j hj))

#print axioms exact_count
end Census.P14OriginalCount
