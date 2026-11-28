import RegisterMarkVerifier
import RegisterGaugeData
import OneCapBulkPredicates

/-! Integer-only predicates for a physical template. The row step and type
are compared to the same packed graph used by the state-marking checker. -/
namespace Census.RegisterPhysical
open OneCap.ResidueData RegisterMarks Projective

structure Packet where
  fan : OneCap.Bulk.Raw
  matrices : OneCap.Bulk.Store
  scales : OneCap.Bulk.Store

def tag (g : Graph) (i : g.Row) := Fin.ofNat 7 (slot g.tags i.val)
def mat (d : Packet) {g : Graph} (i : g.Row) (s t : Fin 4) :=
  OneCap.Bulk.unpack4 (fetch d.matrices (4*i.val+s.val)) t
def scale (d : Packet) {g : Graph} (i : g.Row) (r : Fin 4) : Int :=
  (field (fetch d.scales i.val) (24*r.val) 24 : Nat)
def step (g : Graph) (d : Packet) (i : g.Row) (r : Fin 4) : g.Row :=
  Fin.ofNat _ (field (fetch d.fan.neighbors i.val) (10*r.val) 10)
abbrev Pid (d : Packet) (r : Fin 4) := Fin (fetch d.fan.lasts r.val+1)
def id (d : Packet) {g : Graph} (i : g.Row) (r : Fin 4) : Pid d r :=
  Fin.ofNat _ (field (fetch d.fan.indices i.val) (10*r.val) 10)
def point (d : Packet) (r : Fin 4) (v : Pid d r) :=
  OneCap.Bulk.unpack4 (fetch d.fan.points (fetch d.fan.offsets r.val + v.val))
def score (d : Packet) {g : Graph} (i : g.Row) := OneCap.Bulk.unpack4 (fetch d.fan.scores i.val)
def height (d : Packet) (r : Fin 4) (v : Pid d r) :=
  OneCap.Bulk.unzig (fetch d.fan.peaks (fetch d.fan.offsets r.val + v.val))
def factor (d : Packet) {g : Graph} (i : g.Row) (r : Fin 4) : Int :=
  (field (fetch d.fan.factors i.val) (24*r.val) 24 : Nat)
def route (d : Packet) {g : Graph} (i : g.Row) (m : Fin 16) :=
  OneCap.Bulk.unpackWord 64 (fetch d.fan.paths (16*i.val+m.val))

private def lookup (xs : OneCap.Bulk.Store) (key : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if hi≤lo then 0 else
    let mid := (lo+hi)/2
    let x := fetch xs mid
    if x >>> 10 = key then x % 1024 else if x >>> 10 < key then lookup xs key fuel (mid+1) hi
    else lookup xs key fuel lo mid

def anchor (g : Graph) (d : Packet) (key : Nat) : g.Row :=
  let dict := d.fan.dictionary
  Fin.ofNat _ (lookup dict key 16 0 ((dict.size-1)*24+dict[dict.size-1]!.size))
def faceKey (d : Packet) {g : Graph} (i : g.Row) (m : Fin 16) :=
  OneCap.Bulk.pack4Nat (fun r => if OneCap.Bulk.has m r then (id d i r).val+1 else 0)

def frameOK (M : ZMatrix) : Bool :=
  let m := gram4 M 3 3
  testSim M m && testSim (back M) (49*m) && decide (7*m ≠ 0 ∧
    (∀ i j, mul4 (back M) M i j = if i=j then 7*m else 0) ∧
    (∀ i j, mul4 M (back M) i j = if i=j then 7*m else 0))

def rowOK (g : Graph) (d : Packet) (i : g.Row) := decide (
  id d i g.omitted = id d (0 : g.Row) g.omitted ∧
  (∀ r, step g d i r = g.next i r) ∧
  (∀ r, r ≠ g.omitted →
    let j := step g d i r
    step g d j r = i ∧ (∀ t, id d i t = id d j t ↔ t ≠ r) ∧ 0 < scale d i r ∧
      ∀ s t, mul4 (mat d i) (RegisterGauge.matrixAt (RegisterGauge.index (tag g i) r (tag g j))) s t =
        scale d i r * mat d j s t) ∧
  ∀ r, 0 < factor d i r ∧ ∀ h, fourSum (fun k => mat d i h k *
    OneCap.Bulk.inputCorner (RegisterGauge.representative (tag g i)) r k) =
      factor d i r * point d r (id d i r) h)

def geoOK (g : Graph) (d : Packet) (i : g.Row) := decide (∀ r (v : Pid d r),
  if id d i r = v then OneCap.Bulk.eval4 (score d i) (point d r v) = height d r v
  else OneCap.Bulk.eval4 (score d i) (point d r v) < height d r v)
def pathOK (g : Graph) (d : Packet) (i : g.Row) := decide (∀ m : Fin 16, OneCap.Bulk.has m g.omitted = true →
  (route d i m).foldl (step g d) i = anchor g d (faceKey d i m) ∧
  ∀ r ∈ route d i m, OneCap.Bulk.has m r = false)

def ok (g : Graph) (d : Packet) (i : g.Row) :=
  (frameOK (mat d i) && rowOK g d i) && geoOK g d i && pathOK g d i

end Census.RegisterPhysical
