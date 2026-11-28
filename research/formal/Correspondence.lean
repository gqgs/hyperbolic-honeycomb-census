import Geometry
import RegisterTotals
namespace Census.Geometry

/-- Positions of explicit case/subgroup and side-choice records. An index has
a reproducible data interpretation via witness; recordsLength fixes its size. -/
abbrev Registered := Fin Census.Archive.records.length
def witness (r : Registered) : Nat × Nat := Census.Archive.records.get r

/-- Open geometric obligations on a particular encoder. Different markings of
the same embedded tiling must give the same index, every record must develop,
and equal indices must identify the two geometric tilings by an ambient motion. -/
structure Encodes (code : Tiling → Registered) : Prop where
  invariant : ∀ X Y, ambient.r X Y → code X = code Y
  realizes : Function.Surjective code
  separates : ∀ X Y, code X = code Y → ambient.r X Y

theorem census_of_encoder (code : Tiling → Registered) (h : Encodes code) : CensusClaim := by
  let f : Classes → Registered := Quotient.lift code h.invariant
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ x =>
        induction y using Quotient.inductionOn with | _ y =>
          intro eq
          exact Quotient.sound (h.separates x y eq)
    · intro r
      obtain ⟨x,hx⟩ := h.realizes r
      exact ⟨Quotient.mk _ x,hx⟩
  exact ⟨(Equiv.ofBijective f bij).trans (finCongr Census.Archive.recordsLength)⟩

#print axioms census_of_encoder
end Census.Geometry
