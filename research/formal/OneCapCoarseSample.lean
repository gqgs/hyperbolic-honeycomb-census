import OneCapCoarseFlags
import OneCapResiduePairGeometry

/-! Concrete 24-flag assembly independent of the bulk component tables. -/
namespace Census.OneCap.Coarse
open Geometry OneCap.Physical OneCap.ResidueSample

private theorem sample_state : ResidueData.state (embed 0) = 11 := by decide +kernel
private theorem sample_frame : (ResidueData.rowMotion (ResidueData.frame (embed 0))).toEquiv = 1 := by
  apply ResidueFan.lifts_unique (ResidueData.row_lifts _)
  apply ResidueFan.lifts_id (by decide : (0:Int) < 1)
  decide +kernel

/-- The tetrahedron at the marked state eleven of endpoint zero is the
union of exactly these 24 explicitly placed flag tetrahedra. -/
theorem sample_union : Physical.markedCell 11 = ⋃ j : Fin 24, (ResidueGeo.placed (embed j)).body := by
  have eq := owner_union packetGeometry (0 : LocalRow)
  change (ResidueData.rowMotion (ResidueData.frame (embed 0))).toEquiv '' markedCell (ResidueData.state (embed 0)) = _ at eq
  rw [sample_frame,sample_state] at eq
  simpa using eq

theorem sample_separate : Function.Injective (fun j : Fin 24 => (ResidueGeo.placed (embed j)).body) :=
  flags_injective packetGeometry

theorem sample_kind : Physical.kind 11 = Kind.tetra := by decide +kernel

#print axioms sample_union
end Census.OneCap.Coarse
