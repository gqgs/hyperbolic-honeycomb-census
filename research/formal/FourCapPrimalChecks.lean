import FourCapPrimalData
import FourCapChamber

namespace Census.FourCapPrimal
open Geometry Projective SiteSolids PrimalOrbit Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def alignedKey (k : Nat) : Z4 :=
  let v := faceTable5.key k
  four (-v 0) (-v 1) (-v 2) (v 3)

def table (c : Fin 8) := cornerTables[c.val]!
def D (c : Fin 8) : Diagram (Fin 6) where
  n := (table c).nPred + 1
  root := 0
  vertex j := alignedKey ((table c).ids[j.val]!)
  next j i := Fin.ofNat _ ((table c).transitions[6*j.val+i.val]!)
  parent j := Fin.ofNat _ ((table c).parents[j.val]!)
  via j := (table c).via[j.val]!
  depth j := (table c).depths[j.val]!

def rowKeys (f : Fin 56) := (faceTable5.row f).map Prod.snd
def passive (i : Fin 3) : Fin 6 := ⟨i.val+3,by omega⟩
def onKey (i : Fin 3) (k : Nat) := (passiveKeys[i.val]!)[k]!
def onFace (i : Fin 3) (f : Fin 56) := (passiveFaces[i.val]!)[f.val]!
def baseFace (b : Fin 5) := baseFaces[b.val]!
def baseCorner (b : Fin 5) := baseCorners[b.val]!
def upFace (f : Fin 56) := faceParents[f.val]!
def viaFace (f : Fin 56) := faceVia[f.val]!
def depthFace (f : Fin 56) := faceDepths[f.val]!

theorem integerMirror_eq (i : Fin 6) : integerMirror i = FourCap.mirrorMat i := by
  have eq : ∀ (a : Fin 6) (j k : Fin 4), integerMirror a j k = FourCap.mirrorMat a j k := by decide +kernel
  funext j k; exact eq i j k

def closedCheck (c : Fin 8) := (List.finRange (D c).n).all fun j =>
  (table c).mirrors.all fun i => decide (samePlace (imv (integerMirror i) ((D c).vertex j))
    ((D c).vertex ((D c).next j i)))

theorem closedCert (c : Fin 8) : closedCheck c = true := by fin_cases c <;> decide +kernel

def treeCheck (c : Fin 8) := decide (∀ j : Fin (D c).n, j ≠ (D c).root →
  (D c).via j ∈ (table c).mirrors ∧ (D c).next ((D c).parent j) ((D c).via j) = j ∧
  (D c).depth ((D c).parent j) < (D c).depth j)
theorem treeCert (c : Fin 8) : treeCheck c = true := by fin_cases c <;> decide +kernel

theorem rootCert (c : Fin 8) : (D c).vertex (D c).root = four 0 0 0 1 := by
  have r : ∀ (b : Fin 8) (i : Fin 4), (D b).vertex (D b).root i = four 0 0 0 1 i := by decide +kernel
  funext i; exact r c i

def commonKeys (b : Fin 5) := (List.finRange (D (baseCorner b)).n).map fun j =>
  (table (baseCorner b)).ids[j.val]!

def baseCheck (b : Fin 5) := (rowKeys (baseFace b)).all (commonKeys b).contains &&
  (commonKeys b).all (rowKeys (baseFace b)).contains
theorem baseCert (b : Fin 5) : baseCheck b = true := by fin_cases b <;> decide +kernel

def keyCheck (i : Fin 3) (start : Nat) := (List.range 32).all fun dx =>
  let k := 32*start+dx
  decide (k < indexCount) == false ||
    decide (samePlace (imv (integerMirror (passive i)) (alignedKey k)) (alignedKey (onKey i k)))

theorem keyCert (i : Fin 3) (b : Fin 18) : keyCheck i b.val = true := by
  fin_cases i <;> fin_cases b <;> decide +kernel

def faceCheck (f : Fin 56) := (rowKeys f).all (fun k => decide (k < indexCount)) &&
  (List.finRange 3).all fun i =>
    decide (onFace i (onFace i f) = f) &&
    (rowKeys f).all fun k => (rowKeys (onFace i f)).contains (onKey i k)
theorem faceCert (f : Fin 56) : faceCheck f = true := by fin_cases f <;> decide +kernel

theorem faceTree : ∀ f : Fin 56, (∃ b : Fin 5, f=baseFace b) ∨
    (onFace (viaFace f) (upFace f) = f ∧ depthFace (upFace f) < depthFace f) := by decide +kernel

#print axioms keyCert
#print axioms faceCert
end Census.FourCapPrimal
