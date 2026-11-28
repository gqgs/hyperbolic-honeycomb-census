import OneCapResidueCodes

namespace Census.RegisterPhysical
/-- Assemble a bounded block from independently checked physical rows. -/
theorem block_of_rows {n width b : Nat} {P : Fin n → Bool}
    (h : ∀ j : Fin width, ∀ hj : b*width+j.val < n, P ⟨b*width+j.val,hj⟩ = true) :
    OneCap.ResidueData.block width P b = true := by
  apply List.all_eq_true.mpr
  intro j hj
  by_cases inside : b*width+j < n
  · simpa [inside] using h ⟨j,List.mem_range.mp hj⟩ inside
  · simp [inside]
end Census.RegisterPhysical
