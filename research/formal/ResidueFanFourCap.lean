import ResidueFanCorners

/-! Finite geometric residues at all points of the alternating four-cap chamber. -/
namespace Census.FourCap
open Geometry Set

noncomputable abbrev residue (p : Point) : Subgroup (Equiv.Perm Point) := CornerTable.groupAt p

theorem residue_fixes (p : Point) {g : Equiv.Perm Point} (hg : g ∈ residue p) : g p = p :=
  ResidueFan.fixes wallFix p hg

theorem residue_finite {p : Point} (hp : p ∈ chamber) :
    (residue p : Set (Equiv.Perm Point)).Finite := by
  obtain ⟨c,hc⟩ := active_subset_corner hp
  exact CornerTable.finite_of_fits (c := c) hc

theorem residue_covers {p : Point} (hp : p ∈ chamber) :
    p ∈ interior (⋃ g : residue p, g.val '' chamber) := by
  obtain ⟨c,hc⟩ := active_subset_corner hp
  exact CornerTable.cover_of_fits (c := c) hp hc

theorem residue_return {p : Point} (hp : p ∈ chamber) {g : Equiv.Perm Point} (hg : g ∈ residue p)
    {y : Point} (hy : y ∈ chamber) (hz : g y ∈ chamber) : g y = y ∧ g ∈ residue y := by
  obtain ⟨c,hc⟩ := active_subset_corner hp
  exact CornerTable.representative_of_fits (c := c) hc hg hy hz

theorem residue_nearby {p : Point} (hp : p ∈ chamber) :
    ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, residue y ≤ residue p :=
  ResidueFan.nearbyGroups continuousGap _ hp

#print axioms residue_finite
#print axioms residue_covers
#print axioms residue_return
#print axioms residue_nearby
end Census.FourCap
