import ChamberNearest
import FourCapPrimalOrbit

namespace Census.ChamberNearest
open Set PrimalOrbit

/-- Translate the subgroup-closure certificate into a word orbit, in the
format used by the finite primal-cell vertex certificates. -/
theorem Data.atOrbit_eq_words {I X : Type*} (D : Data X I) (c seed : X) (J : List I)
    (incidence : ∀ i, D.gap i c = 0 ↔ i ∈ J) :
    D.atOrbit c seed = orbit (fun i x => D.reflect i x) J seed := by
  let W := orbit (fun i x => D.reflect i x) J seed
  have base : seed ∈ W := ⟨[], by simp, rfl⟩
  have step (i y) (hi : i ∈ J) (hy : y ∈ W) : D.reflect i y ∈ W := by
    obtain ⟨w,hw,rfl⟩ := hy
    exact ⟨i::w,by simpa using And.intro hi hw,rfl⟩
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    change g seed ∈ W
    induction hg using Subgroup.closure_induction_left with
    | one => exact base
    | mul_left r h g _ ih =>
      obtain ⟨i,hi,rfl⟩ := h
      exact step i _ ((incidence i).mp hi) ih
    | inv_mul_cancel r h g _ ih =>
      obtain ⟨i,hi,rfl⟩ := h
      have e : (D.reflect i)⁻¹ (g seed) = D.reflect i (g seed) :=
        (D.reflect i).injective (by rw [D.invol]; exact (D.reflect i).apply_symm_apply _)
      change (D.reflect i)⁻¹ (g seed) ∈ W
      rw [e]
      exact step i _ ((incidence i).mp hi) ih
  · rintro ⟨w,hw,rfl⟩
    induction w with
    | nil => exact D.orbitSeed c seed
    | cons i w ih =>
      exact D.orbitMirror ((incidence i).mpr (hw i (by simp)))
        (ih (fun k hk => hw k (List.mem_cons_of_mem _ hk)))

#print axioms Data.atOrbit_eq_words
end Census.ChamberNearest
