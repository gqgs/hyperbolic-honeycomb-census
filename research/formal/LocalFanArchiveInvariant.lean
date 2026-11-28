import LocalFanArchiveCheck
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

namespace Census.Geometry.Recovery.SiteSphere.ArchiveLink
open Census.LocalFanTrace
def intVertices (c : Fin 6) : Finset Z :=
  ((List.range (faces c).length).flatMap (fun i => (List.finRange 3).map (sourcePoint c i))).toFinset
def zeroPairs (c : Fin 6) : Finset (Z × Z) :=
  ((intVertices c) ×ˢ (intVertices c)).filter fun t => Metric.dot t.1 t.2=0
def signature (c : Fin 6) : Nat := ![96,76,60,72,120,48] c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zero_count (c : Fin 6) : (zeroPairs c).card=signature c := by fin_cases c <;> decide +kernel
theorem signature_inj : Function.Injective signature := by unfold Function.Injective; decide +kernel
#print axioms zero_count
end Census.Geometry.Recovery.SiteSphere.ArchiveLink
