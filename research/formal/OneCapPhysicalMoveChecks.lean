import OneCapPhysicalMoveData
import OneCapAction
namespace Census.OneCap.Physical
open Projective Geometry SiteSolids
set_option maxRecDepth 130000
set_option maxHeartbeats 0

def targetSeed (e : Fin 2) (q : Fin 56) (r : Fin 4) (z : Z3) : Z3 :=
  let src := next e q r
  let i := (sites (kind src)).idxOf z
  let code := moveCodes[224*e.val+4*q.val+r.val]!
  (sites (kind q))[(code >>> (5*i)) % 32]!

def preservesFlags (e : Fin 2) (q : Fin 56) (r : Fin 4) :=
  let n := next e q r
  (sites (kind n)).all (fun z =>
    let w := targetSeed e q r z
    if ∃ j : Fin 4, j ≠ r ∧ level n j z = 0 then
      decide (w ∈ sites (kind q) ∧ samePlace (imv (shiftMat e q r) (image n z)) (image q w) ∧
        ∀ j : Fin 4, j ≠ r → level n j z = 0 → level q j w = 0)
    else true)

theorem move_checked (e : Fin 2) (q : Fin 56) (r : Fin 4) : preservesFlags e q r = true := by
  fin_cases e <;> fin_cases q <;> decide +revert +kernel

#print axioms move_checked
end Census.OneCap.Physical
