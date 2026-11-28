import OneCapRootData
import FaceReality

namespace Census.OneCap.RootData
open Projective Geometry SiteSolids
set_option maxRecDepth 120000
set_option maxHeartbeats 0

def src (k : Key) := sourceRows[k.val]!
def dst (k : Key) := targetRows[k.val]!
def matId (k : Key) := frameRows[k.val]!
def sitesOf (f : Fin 56) := sites (setup0.kind f)
def column (f : Fin 56) := rawImage (setup0.place f) (setup0.kind f)
def unpack (code : Nat) (i : Nat) := (code >>> (5*i)) % 32
def toSite (k : Key) (z : Z3) : Z3 :=
  (sitesOf (dst k))[unpack forwardRows[k.val]! ((sitesOf (src k)).idxOf z)]!
def fromSite (k : Key) (z : Z3) : Z3 :=
  (sitesOf (src k))[unpack reverseRows[k.val]! ((sitesOf (dst k)).idxOf z)]!

def entryOK (k : Key) : Bool :=
  ((sitesOf (src k)).all fun z =>
    let w := toSite k z
    decide (w ∈ sitesOf (dst k) ∧
      samePlace (imv (ResidueData.frameMat (matId k)) (column (src k) z)) (column (dst k) w))) &&
  ((sitesOf (dst k)).all fun w => decide (fromSite k w ∈ sitesOf (src k) ∧ toSite k (fromSite k w) = w))

theorem entry_checked (k : Key) : entryOK k = true := by
  fin_cases k <;> decide +kernel

def key {e : Fin 2} (i : ResidueData.Row e 0) : Key := proofRows[i.val]!
def start (e : Fin 2) : ResidueData.Row e 0 := ⟨0,Nat.zero_lt_succ _⟩
def gallery (f : Fin 56) := paths[f.val]!
def stop (e : Fin 2) (f : Fin 56) : ResidueData.Row e 0 :=
  (gallery f).foldl ResidueData.nextRow (start e)

theorem read_row (e : Fin 2) (i : ResidueData.Row e 0) :
    matId (key i) = ResidueData.frame i ∧ src (key i) = Physical.owner (ResidueData.state i) := by
  fin_cases e <;> decide +revert +kernel

theorem first_row (e : Fin 2) : ResidueData.state (start e) = 0 ∧
    ∀ i j, ResidueData.frameMat (ResidueData.frame (start e)) i j = if i=j then 1 else 0 := by
  fin_cases e <;> decide +kernel

theorem reaches (e : Fin 2) (f : Fin 56) :
    0 ∉ gallery f ∧ dst (key (stop e f)) = f := by
  fin_cases e <;> decide +revert +kernel

#print axioms entry_checked
#print axioms read_row
#print axioms reaches
end Census.OneCap.RootData
