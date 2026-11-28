import OneCapResidueMatrices
namespace Census.OneCap.ResidueData
set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem delta_actual (s : ShiftId) : deltaMat s = OneCap.forward s := by
  have h : ∀ (i : ShiftId) (j k : Fin 4), deltaMat i j k = OneCap.forward i j k := by decide +kernel
  exact funext (fun j => funext (h s j))

theorem registered_agree : ∀ e q r, registeredNext e q r = OneCap.next e q r ∧
    registeredIndex e q r = OneCap.index e q r := by decide +kernel

theorem all_states (e : Fin 2) (k : Fin 4) :
    ∀ q, state (representative e k q) = q := by fin_cases e <;> fin_cases k <;> decide +kernel

theorem edge_checked (e : Fin 2) (k : Fin 4) (a : Row e k) (r : Fin 4) (hr : r ≠ k) :
    state (nextRow a r) = OneCap.next e (state a) r ∧
    sourceId (proofId a r) = frame a ∧ shiftId (proofId a r) = OneCap.index e (state a) r ∧
    resultId (proofId a r) = frame (nextRow a r) := by
  obtain ⟨stateEq,src,shiftEq,dst⟩ := of_decide_eq_true (row_pass e k a) r hr
  exact ⟨stateEq.trans (registered_agree _ _ _).1,src,shiftEq.trans (registered_agree _ _ _).2,dst⟩

#print axioms edge_checked
end Census.OneCap.ResidueData
