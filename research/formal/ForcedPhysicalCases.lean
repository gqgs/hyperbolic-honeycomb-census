import ForcedPhysical
import ForcedPhysicalData
import LocalLinkGraph
import EndpointLanguageTen

namespace Census.Geometry.Recovery.ForcedPhysical
open RegisterGauge LocalLinkTables EndpointLanguage.Ten
set_option maxRecDepth 80000
set_option maxHeartbeats 0

/-- The Waterman state is read from a single metric tag. -/
def watermanModel : Model (graph 4) (Fin p4_0.n) where
  row := forcedRow4
  step := (input 8).accept.rank
  tag := stateType (p:=p4_0)
  tags := by decide +kernel
  steps := by decide +kernel
  zero := by decide +kernel
  separate := by
    have inj : ∀ i j : Fin p4_0.n, stateType i=stateType j → i=j := by decide +kernel
    intro i j h
    exact inj i j (h [])

/-- The pair of tags at walks 23 and 323 around an edge already determines
the entire fourteen-state projection of this alternating link. -/
def alternatingModel : Model (graph 5) (Fin p5_0.n) where
  row := forcedRow5
  step := (input 9).accept.rank
  tag := stateType (p:=p5_0)
  tags := by decide +kernel
  steps := by decide +kernel
  zero := by decide +kernel
  separate := by
    let obs (i : Fin p5_0.n) (w : List (Fin 2)) := stateType (fan (input 9).accept.rank i w)
    have inj : ∀ i j : Fin p5_0.n,
        obs i [0,1]=obs j [0,1] → obs i [1,0,1]=obs j [1,0,1] → i=j := by decide +kernel
    intro i j h
    exact inj i j (h [0,1]) (h [1,0,1])

#print axioms watermanModel
#print axioms alternatingModel
end Census.Geometry.Recovery.ForcedPhysical
