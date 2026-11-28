import OneCapPhysicalData

namespace Census.OneCap.Physical
open Projective Geometry SiteSolids
set_option maxRecDepth 130000
set_option maxHeartbeats 0

abbrev kind (q : Fin 56) := setup0.kind (owner q)
abbrev place (q : Fin 56) := setup0.place (owner q)
def image (q : Fin 56) (z : Z3) := rawImage (place q) (kind q) z
def level (q : Fin 56) (r : Fin 4) (z : Z3) := Setup.evalN (normal q r) (image q z)
/-- Model sites of the exposed face in this rank flag. -/
def chain (q : Fin 56) (r : Fin 4) := (sites (kind q)).filter (fun z => level q r z == 0)
def total (q : Fin 56) (r : Fin 4) (k : Fin 4) :=
  ((chain q r).map fun z => image q z k).sum

def centerCheck (q : Fin 56) (r : Fin 4) := decide (0 < total q r 3 ∧
  ∀ k : Fin 4, total q r k * corners q r 3 = corners q r k * total q r 3)

/-- Complete model-vertex row at each face, including the exact support test
and all four homogeneous coordinates of its Lorentz barycenter. -/
def flagCheck (q : Fin 56) : Bool :=
  (List.finRange 4).all (fun r => centerCheck q r &&
    (sites (kind q)).all (fun z => decide (level q r z ≤ 0))) &&
  decide ((chain q 0).length = 1 ∧ (chain q 1).length = 2 ∧
    ((chain q 2).length = 3 ∨ (chain q 2).length = 4 ∨ (chain q 2).length = 6) ∧
    chain q 3 = sites (kind q) ∧
    ∀ j : Fin 3, (chain q j.castSucc).all (fun z => (chain q j.succ).contains z) = true)

/-- The cell center scores strictly above every other root cone's support. -/
def centerWins (q : Fin 56) := decide (∀ g : Fin 56, g ≠ owner q →
  Setup.evalN (setup0.fan.normal g) (corners q 3) * setup0.fan.height (owner q) <
  Setup.evalN (setup0.fan.normal (owner q)) (corners q 3) * setup0.fan.height g)

def ray (q : Fin 56) (i : Fin 3) := setup0.fan.ray (owner q) (slot q i)
def rankShape (q : Fin 56) := decide (Function.Injective (slot q) ∧
  ∀ i : Fin 3, ∃ z ∈ chain q 3, Setup.atRay (ray q i) (image q z) ∧
  ∀ j : Fin 3, z ∈ chain q j.succ ↔ i.val ≤ j.val)

theorem rows_checked (q : Fin 56) : flagCheck q = true := by fin_cases q <;> decide +kernel
theorem centers_checked (q : Fin 56) : centerWins q = true := by fin_cases q <;> decide +kernel

#print axioms rows_checked
#print axioms centers_checked
end Census.OneCap.Physical
