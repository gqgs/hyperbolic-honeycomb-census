import P25SparseBase
import P25SharedP0078Data

namespace Census.TrivialForest.P25Sparse
open TrivialMask P25SharedRup

abbrev LowBank := TrivialUpperTree.Universal p2_5 (P25SharedRup.table P0078.code) 135856
private theorem zeroRow : P25SharedRup.table P0078.code 57140 = [516] := by decide +kernel

theorem lowZero (h : LowBank) : count p2_5 (mask [258])=0 := by
  apply zero_of
  intro ids hs
  obtain ⟨u,mem,on⟩ := h ids hs.1 57140 (by decide)
  rw [zeroRow] at mem
  obtain rfl := List.mem_singleton.mp mem
  have off : (mask ids).testBit 258 = false := on
  have yes := (below_iff _ _).mp hs.2 258 (by simp)
  simp_all
#print axioms lowZero
end Census.TrivialForest.P25Sparse
