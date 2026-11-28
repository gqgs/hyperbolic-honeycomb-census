import OneCapResidueData

/-! Finite integer predicates for the one-cap lifted galleries. -/
namespace Census.OneCap.ResidueData
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def fetch (table : Array (Array Nat)) (i : Nat) : Nat := (table[i/24]!)[i%24]!
def field (w pos width : Nat) := (w >>> pos) % (2^width)
abbrev ZMatrix := Fin 4 → Fin 4 → Int
def readMatrix (v : Nat) : ZMatrix := fun i j =>
  ((field v (12*(4*i.val+j.val)) 12 : Nat) : Int) - 2048
def frameMat (f : FrameId) : ZMatrix := readMatrix (fetch frames f.val)
def deltaMat (s : ShiftId) : ZMatrix := readMatrix (fetch shifts s.val)
def rawWeight (i : Fin 4) : Int := if i=3 then 1 else -7
def fourSum (a : Fin 4 → Int) := a 0 + a 1 + a 2 + a 3
def gram4 (a : ZMatrix) (i j : Fin 4) := fourSum (fun k => rawWeight k * a k i * a k j)
def mul4 (a b : ZMatrix) (i j : Fin 4) := fourSum (fun k => a i k * b k j)
def back (a : ZMatrix) : ZMatrix := fun i j => (if i=3 then 7 else -1)*rawWeight j*a j i
def frameFactor (f : FrameId) : Int := gram4 (frameMat f) 3 3
def testSim (a : ZMatrix) (m : Int) := decide (0 < m ∧ 0 < a 3 3 ∧
  ∀ i j, gram4 a i j = if i=j then m*rawWeight i else 0)
def frameOK (f : FrameId) : Bool :=
  let a := frameMat f
  let m := frameFactor f
  testSim a m && testSim (back a) (49*m) && decide (7*m ≠ 0 ∧
    (∀ i j, mul4 (back a) a i j = if i=j then 7*m else 0) ∧
    (∀ i j, mul4 a (back a) i j = if i=j then 7*m else 0))

def sourceId (i : ProductId) : FrameId := Fin.ofNat _ (field (fetch products i.val) 0 8)
def shiftId (i : ProductId) : ShiftId := Fin.ofNat _ (field (fetch products i.val) 8 4)
def resultId (i : ProductId) : FrameId := Fin.ofNat _ (field (fetch products i.val) 12 8)
def multiplier (i : ProductId) : Int := ((fetch products i.val) >>> 20 : Nat)

def productOK (i : ProductId) := decide (0 < multiplier i ∧ ∀ j k,
  mul4 (frameMat (sourceId i)) (deltaMat (shiftId i)) j k = multiplier i * frameMat (resultId i) j k)


def last (e : Fin 2) (k : Fin 4) := (if e=0 then last0 else last1)[k.val]!
abbrev Row (e : Fin 2) (k : Fin 4) := Fin (last e k + 1)
def rowWords (e : Fin 2) (k : Fin 4) : Array (Array Nat) :=
  (if e=0 then #[rows00,rows01,rows02,rows03] else #[rows10,rows11,rows12,rows13])[k.val]!
def code {e k} (a : Row e k) := fetch (rowWords e k) a.val
def bits (w pos width : Nat) := (w >>> pos) % (2^width)
def state {e k} (a : Row e k) : Fin 56 := Fin.ofNat _ (bits (code a) 0 6)
def frame {e k} (a : Row e k) : FrameId := Fin.ofNat _ (bits (code a) 6 8)
def nextRow {e k} (a : Row e k) (r : Fin 4) : Row e k :=
  Fin.ofNat _ (bits (code a) (14+20*r.val) 10)
def proofId {e k} (a : Row e k) (r : Fin 4) : ProductId :=
  Fin.ofNat _ (bits (code a) (24+20*r.val) 10)
def representative (e : Fin 2) (k : Fin 4) (q : Fin 56) : Row e k :=
  Fin.ofNat _ ((if e=0 then first0 else first1)[k.val]!)[q.val]!

def registeredNext (e : Fin 2) (q : Fin 56) (r : Fin 4) : Fin 56 :=
  Fin.ofNat _ (fetch rawNext (224*e.val+4*q.val+r.val))
def registeredIndex (e : Fin 2) (q : Fin 56) (r : Fin 4) : ShiftId :=
  Fin.ofNat _ (fetch rawShift (224*e.val+4*q.val+r.val))
def edgeOK (e : Fin 2) (k : Fin 4) (a : Row e k) := decide (∀ r : Fin 4, r ≠ k →
  let i := proofId a r
  let b := nextRow a r
  state b = registeredNext e (state a) r ∧
    sourceId i = frame a ∧ shiftId i = registeredIndex e (state a) r ∧ resultId i = frame b)



/-- Evaluate one bounded block, padding the last block with true. -/
def block {n : Nat} (width : Nat) (predicate : Fin n → Bool) (b : Nat) : Bool :=
  (List.range width).all fun j =>
    if h : b*width+j < n then predicate ⟨b*width+j,h⟩ else true

theorem from_blocks {n width : Nat} {predicate : Fin n → Bool}
    (positive : 0 < width) (bound : n ≤ 32 * width)
    (checked : ∀ b : Fin 32, block width predicate b.val = true)
    (i : Fin n) : predicate i = true := by
  let b := i.val / width
  let j := i.val % width
  have hb : b < 32 := (Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_lt_of_le i.isLt bound)
  have hj : j < width := Nat.mod_lt _ positive
  have ij : b*width+j=i.val := by
    dsimp [b,j]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have inside : b*width+j<n := ij ▸ i.isLt
  have selected := List.all_eq_true.mp (checked ⟨b,hb⟩) j (List.mem_range.mpr hj)
  change (if h : b*width+j<n then predicate ⟨b*width+j,h⟩ else true) = true at selected
  rw [dif_pos inside] at selected
  exact (Fin.ext ij : (⟨b*width+j,inside⟩ : Fin n) = i) ▸ selected

def rowBlock (b : Fin 32) := (List.finRange 2).all (fun e =>
  (List.finRange 4).all (fun k => block 20 (edgeOK e k) b.val))

theorem rowBlockOf {b : Fin 32} (test : ∀ (e : Fin 2) (k : Fin 4), block 20 (edgeOK e k) b.val = true) :
    rowBlock b = true := List.all_eq_true.mpr (fun e _ => List.all_eq_true.mpr (fun k _ => test e k))

end Census.OneCap.ResidueData
