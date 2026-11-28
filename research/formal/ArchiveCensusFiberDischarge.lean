import ArchiveCensusElevenBounds

namespace Census.ArchiveAmbient.Certified
open Geometry TrivialMask P14DirectSlices P14DirectColumn

/-- The original one-cap upper bounds and the adjacent-cap entries outside a
specified list. Every listed entry requires a proved original-selector upper. -/
def RemainingAfter (done : List (Nat × Nat)) : Prop :=
  count p0_5 (2^1) ≤ 21406 ∧ count p0_5 (2^3) ≤ 3096 ∧
    ∀ i ∈ first, ∀ j ∈ unrestrictedColumns, (i,j) ∉ done → cell i j ≤ proposed i j

theorem discharge_fibers (done : List (Nat × Nat))
    (checked : ∀ e ∈ done, cell e.1 e.2 ≤ proposed e.1 e.2) :
    markedTotal = 89868 ↔ RemainingAfter done := by
  rw [raw_total_iff_eleven]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,fun i hi j hj _ => h i hi j hj⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,fun i hi j hj => ?_⟩
    by_cases present : (i,j) ∈ done
    · exact checked (i,j) present
    · exact h i hi j hj present

#print axioms discharge_fibers
end Census.ArchiveAmbient.Certified
