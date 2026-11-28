import OneCapResidueSampleData

/-! Exact finite geometric separation and face-fixing galleries for the 24
developed flags in endpoint zero's cell-center residue over state eleven.
The statements concern real projective frame representatives through their
positive integer columns. -/
namespace Census.OneCap.ResidueSample
open ResidueData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev LocalRow := Fin 24
def embed (a : LocalRow) : Row 0 3 := Fin.ofNat _ (start+a.val)
def signed (v : Nat) : Int :=
  if v % 2=0 then ((v/2 : Nat) : Int) else -((v/2 : Nat) : Int)-1
def unpack (v : Nat) (j : Fin 4) : Int := signed (field v (32*j.val) 32)
def coordinate (a : LocalRow) (j : Fin 4) := unpack (fetch coordinates (4*a.val+j.val))
def factor (a : LocalRow) (j : Fin 4) : Int := (fetch factors (4*a.val+j.val) : Nat)
def prototypeCorner (q : Fin 56) (r : Fin 4) := unpack (fetch prototypes (4*q.val+r.val))
def rawFour (a : LocalRow) (j k : Fin 4) : Int :=
  fourSum (fun h => frameMat (frame (embed a)) k h * prototypeCorner (state (embed a)) j h)

def packet (a b : LocalRow) := fetch packets (24*a.val+b.val)
def normal (a b : LocalRow) := unpack (fetch normals (field (packet a b) 4 10))
def common (a b : LocalRow) (r : Fin 4) := field (packet a b) r.val 1 = 1
instance (a b : LocalRow) (r : Fin 4) : Decidable (common a b r) := inferInstanceAs (Decidable (_ = _))
def word (a b : LocalRow) : List (Fin 4) :=
  (List.range (field (packet a b) 14 4)).map (fun j => Fin.ofNat _ (field (packet a b) (18+2*j) 2))
def evalFour (l p : Fin 4 → Int) : Int := fourSum (fun h => l h * p h)

def PairOK (a b : LocalRow) := decide (
  (word a b).foldl nextRow (embed a) = embed b ∧ (∀ r ∈ word a b, ¬ common a b r) ∧
  ∀ j : Fin 4, if common a b j then
      (∀ h, coordinate a j h = coordinate b j h) ∧ evalFour (normal a b) (coordinate a j) = 0
    else 0 < evalFour (normal a b) (coordinate a j) ∧ evalFour (normal a b) (coordinate b j) < 0)

end Census.OneCap.ResidueSample
