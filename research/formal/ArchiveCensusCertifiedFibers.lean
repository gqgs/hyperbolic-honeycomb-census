import ArchiveCensusFiberDischarge
import P14SettledMatrix

namespace Census.ArchiveAmbient.Certified.Fibers
open Geometry
attribute [local irreducible] markedTotal Geometry.CensusClaim Geometry.OrientedCensusClaim RemainingAfter

theorem raw_iff_remaining : markedTotal = 89868 ↔ RemainingAfter settled :=
  discharge_fibers settled resolved

theorem counts_of_remaining (h : RemainingAfter settled) : CensusClaim ∧ OrientedCensusClaim :=
  counts_of_raw_upper (Nat.le_of_eq (raw_iff_remaining.mpr h))

#print axioms raw_iff_remaining
#print axioms counts_of_remaining
end Census.ArchiveAmbient.Certified.Fibers
