import P05Chart1Fiber
import P05FastGeometry

namespace Census.P05Chart1.Fiber
open TrivialMask TrivialCompact BitRup.Lanes
set_option Elab.async false

def fastSource (keys : Nat → List Nat) (size : Nat) (row : Nat → Nat)
    (raw : Nat → List Nat) (hint : Nat → Hint) (i : Nat) : Bool :=
  decide (row i=mask (raw i)) &&
    P05FastPaths.compact (fun t => mask (keys t)) size (raw i) (hint i)

theorem fastSource_eq (keys size row raw hint) :
    fastSource keys size row raw hint=sourceTest keys size row raw hint := by
  funext i
  simp only [fastSource,sourceTest,P05FastPaths.compact_eq]

/-- A complete page keeps its original `sourceTest` proposition. -/
theorem fastSegment (keys size row raw hint start len)
    (ok : BitRup.Lanes.segment (fastSource keys size row raw hint) start len=true) :
    BitRup.Lanes.segment (sourceTest keys size row raw hint) start len=true := by
  rwa [←fastSource_eq]

#print axioms fastSegment
end Census.P05Chart1.Fiber
