import FourCapPrimalEdges

/-! The finite ordered root flags, with the three genuine spatial passive
reflections, their 14 orbits, and the rank-one through rank-three incidence
permutations of the registered model p5_0. -/
namespace Census.FourCapPrimal
open Geometry PrimalOrbit SiteSolids Set
set_option maxHeartbeats 0
set_option maxRecDepth 50000

abbrev RootFlag := Fin 336
def faceOf (a : RootFlag) : Fin 56 := ⟨a.val / 6,by omega⟩
def slotOf (a : RootFlag) (s : Fin 3) := (slotPerms[a.val%6]!)[s.val]!
def rayOf (a : RootFlag) (s : Fin 3) := rayId (faceOf a) (slotOf a s)
def mark (a : RootFlag) := flagLabels[a.val]!
def leader (t : Fin 14) := flagRoots[t.val]!
def flagStep (i : Fin 3) (a : RootFlag) := (flagImages[i.val]!)[a.val]!
def parentFlag (a : RootFlag) := flagParents[a.val]!
def viaFlag (a : RootFlag) := flagVia[a.val]!
def depthFlag (a : RootFlag) := flagDepths[a.val]!
def rankOne (a : RootFlag) := move1[a.val]!
def rankTwo (a : RootFlag) := move2[a.val]!
def rankThree (a : RootFlag) := move3[a.val]!

def motifs : List (Int × Int × Int) := [(54,54,63),(54,54,72),(54,63,54),(54,72,54),
  (63,54,54),(72,54,54),(72,72,72)]
def gramPair (a : RootFlag) (i j : Fin 3) :=
  Links.dot (linkRay (rayOf a i)) (linkRay (rayOf a j))
def metricTag (a : RootFlag) := motifs.idxOf (gramPair a 0 1,gramPair a 0 2,gramPair a 1 2)

def imageTest (a : RootFlag) := decide (∀ i : Fin 3,
  mark (flagStep i a) = mark a ∧ flagStep i (flagStep i a) = a ∧
  faceOf (flagStep i a) = onFace i (faceOf a) ∧
  ∀ s : Fin 3, rayOf (flagStep i a) s = edgeStep i (rayOf a s))
def rankTest (a : RootFlag) := decide (
  slot p5_0.tags (mark a).val = metricTag a ∧
  slot p5_0.orders (mark a).val = (if gramPair a 0 1 = 54 then 6 else if gramPair a 0 1 = 63 then 4 else 3) ∧
  slot p5_0.s₁ (mark a).val = (mark (rankOne a)).val ∧
  slot p5_0.s₂ (mark a).val = (mark (rankTwo a)).val ∧
  slot p5_0.s₃ (mark a).val = (mark (rankThree a)).val ∧
  faceOf (rankOne a) = faceOf a ∧ faceOf (rankTwo a) = faceOf a ∧
  faceOf (rankThree a) = setup5.fan.across (faceOf a) (slotOf a 2) ∧
  rayOf (rankOne a) 0 = rayOf a 1 ∧ rayOf (rankOne a) 1 = rayOf a 0 ∧ rayOf (rankOne a) 2 = rayOf a 2 ∧
  rayOf (rankTwo a) 0 = rayOf a 0 ∧ rayOf (rankTwo a) 1 = rayOf a 2 ∧ rayOf (rankTwo a) 2 = rayOf a 1 ∧
  rayOf (rankThree a) 0 = rayOf a 0 ∧ rayOf (rankThree a) 1 = rayOf a 1 ∧ rayOf (rankThree a) 2 ≠ rayOf a 2)

def block (test : RootFlag → Bool) (b : Fin 21) :=
  (List.range 16).all fun k => test (Fin.ofNat 336 (16*b.val+k))
theorem full {test : RootFlag → Bool} (h : ∀ b, block test b = true) (a : RootFlag) : test a = true := by
  let b : Fin 21 := ⟨a.val/16,by omega⟩
  have atA := List.all_eq_true.mp (h b) (a.val%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : Fin.ofNat 336 (16*b.val + a.val%16) = a := by
    apply Fin.ext
    change (16*(a.val/16)+a.val%16)%336 = a.val
    rw [Nat.div_add_mod,Nat.mod_eq_of_lt a.isLt]
  simpa only [eq] using atA

end Census.FourCapPrimal
