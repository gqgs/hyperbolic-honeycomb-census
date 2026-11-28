import OneCapBulkData

/-! Kernel predicates for one common supporting piecewise-linear function
and face-restricted gallery forest in each actual three-rank residue. -/
namespace Census.OneCap.Bulk
open ResidueData
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def unzig (u : Nat) : Int := if u%2=0 then (u/2 : Nat) else -((u/2:Nat):Int)-1
def unpack4 (w : Nat) (i : Fin 4) := unzig (field w (72*i.val) 72)
def inputCorner (q : Fin 56) (r i : Fin 4) := unpack4 (fetch inputCorners (4*q.val+r.val)) i
abbrev Pid (b : ComponentId) (r : Fin 4) := Fin (fetch (db b).lasts r.val+1)
def vid (b : ComponentId) (i : Row b) (r : Fin 4) : Pid b r :=
  Fin.ofNat _ (field (fetch (db b).indices i.val) (10*r.val) 10)
def pool {b : ComponentId} {r : Fin 4} (v : Pid b r) := fetch (db b).offsets r.val + v.val
def point (b : ComponentId) (r : Fin 4) (v : Pid b r) := unpack4 (fetch (db b).points (pool (b:=b) (r:=r) v))
def coordinate (b : ComponentId) (i : Row b) (r : Fin 4) := point b r (vid b i r)
def score (b : ComponentId) (i : Row b) := unpack4 (fetch (db b).scores i.val)
def height (b : ComponentId) (r : Fin 4) (v : Pid b r) := unzig (fetch (db b).peaks (pool (b:=b) (r:=r) v))
def eval4 (l p : Fin 4 → Int) := fourSum (fun j => l j * p j)
def factor (b : ComponentId) (i : Row b) (r : Fin 4) : Int :=
  (field (fetch (db b).factors i.val) (24*r.val) 24 : Nat)
def fastNext (b : ComponentId) (i : Row b) (r : Fin 4) : Row b :=
  Fin.ofNat _ (field (fetch (db b).neighbors i.val) (10*r.val) 10)

def bitsOf (f : Fin 4 → Bool) : Fin 16 := Fin.ofNat 16
  ((if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0)+(if f 3 then 8 else 0))
def has (m : Fin 16) (r : Fin 4) := m.val.testBit r.val

def bitSum (p q r s : Bool) : Fin 16 := Fin.ofNat 16
  ((if p then 1 else 0)+(if q then 2 else 0)+(if r then 4 else 0)+(if s then 8 else 0))
private theorem bitSum_spec : ∀ (p q r s : Bool) (j : Fin 4),
    has (bitSum p q r s) j = ([p,q,r,s][j.val]!) := by decide +kernel

theorem bitsOf_apply (f : Fin 4 → Bool) (r : Fin 4) : has (bitsOf f) r = f r := by
  change has (bitSum (f 0) (f 1) (f 2) (f 3)) r = _
  rw [bitSum_spec]
  rcases r with ⟨n,hn⟩
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => omega

def pack4Nat (f : Fin 4 → Nat) := f 0 + (f 1 <<< 10) + (f 2 <<< 20) + (f 3 <<< 30)
def faceKey (b : ComponentId) (i : Row b) (m : Fin 16) : Nat :=
  pack4Nat (fun r => if has m r then (vid b i r).val+1 else 0)

private def lookup (xs : Store) (key : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if hi≤lo then 0 else
    let mid := (lo+hi)/2
    let x := fetch xs mid
    if x >>> 10 = key then x % 1024 else if x >>> 10 < key then lookup xs key fuel (mid+1) hi
    else lookup xs key fuel lo mid

def anchor (b : ComponentId) (key : Nat) : Row b :=
  let d := (db b).dictionary
  Fin.ofNat _ (lookup d key 16 0 ((d.size-1)*24+d[d.size-1]!.size))

def unpackWord : Nat → Nat → List (Fin 4)
  | 0, _ => []
  | fuel+1, w => if w ≤ 1 then [] else Fin.ofNat 4 (w%4)::unpackWord fuel (w/4)

def route (b : ComponentId) (i : Row b) (m : Fin 16) : List (Fin 4) :=
  unpackWord 64 (fetch (db b).paths (16*i.val+m.val))

def rowCond (b : ComponentId) (i : Row b) := decide (
  (embed b i).val = start b+i.val ∧ vid b i (omitted b) = vid b (0 : Row b) (omitted b) ∧
  (∀ r, embed b (fastNext b i r) = nextRow (embed b i) r ∧ fastNext b (fastNext b i r) r = i) ∧
  (∀ r, 0 < factor b i r ∧ ∀ h, fourSum (fun k => frameMat (frame (embed b i)) h k *
    inputCorner (state (embed b i)) r k) = factor b i r * coordinate b i r h))

def geoCond (b : ComponentId) (i : Row b) := decide (∀ (r : Fin 4) (v : Pid b r),
  if vid b i r = v then eval4 (score b i) (point b r v) = height b r v
  else eval4 (score b i) (point b r v) < height b r v)

def pathCond (b : ComponentId) (i : Row b) := decide (∀ m : Fin 16, has m (omitted b) = true →
  (route b i m).foldl (fastNext b) i = anchor b (faceKey b i m) ∧
  ∀ r ∈ route b i m, has m r = false)

def allOK (b : ComponentId) (i : Row b) := (rowCond b i && geoCond b i) && pathCond b i

end Census.OneCap.Bulk
