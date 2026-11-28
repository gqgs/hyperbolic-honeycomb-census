import P05FastPathData
import trivial_search_compact

namespace Census.P05FastPaths
open TrivialMask TrivialChain TrivialChain.p0_5 PositiveSearch EndpointPartition TrivialCompact
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192
set_option Elab.async false

def bitQ (m i : Nat) : Bool := decide (m / 2^i % 2 = 1)
theorem bit_eq (m i : Nat) : bitQ m i = m.testBit i := Nat.testBit_eq_decide_div_mod_eq.symm
def lane (v i : Nat) := (v / 2^(9*i)) % 512
theorem lane_eq (m i : Nat) : lane m i = slot m i := by
  simp only [lane,slot,Nat.shiftRight_eq_div_pow]
def activeQ (x i : Nat) := bitQ ((opt i).getD default).domain x
theorem active_eq (x i : Nat) : activeQ x i = active problem x i := by
  simp only [activeQ,active,opt_eq,bit_eq]
def predQ (i x : Nat) : Option Nat := do
  let s ← opt i
  if x<336 && bitQ s.domain x then some (lane s.value x) else none
theorem pred_eq (i x : Nat) : predQ i x = prediction problem i x := by
  simp only [predQ,prediction,opt_eq,bit_eq,lane_eq,show problem.n=336 from rfl]

def infer (ns : List Nat) (x : Nat) : Nat → Option (List Nat × Nat)
  | 0 => some ([],x)
  | k+1 => do
    let i ← ns.find? (activeQ x)
    let y ← predQ i x
    let (tail,z) ← infer ns (lane problem.s₁ y) k
    return (i::tail,z)

theorem infer_eq (ns : List Nat) (x k : Nat) : infer ns x k = inferRoute problem ns x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [infer,inferRoute,show activeQ x = active problem x from funext (active_eq x),pred_eq,lane_eq,ih]

def traceQ (m x : Nat) : List Nat → Option Nat
  | [] => some x
  | i::is => do
    if !bitQ m i then none else
      let y ← predQ i x
      traceQ m (lane problem.s₁ y) is

theorem trace_eq (m x : Nat) (is : List Nat) : traceQ m x is=TrivialChain.trace problem m x is := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simp only [traceQ,TrivialChain.trace,bit_eq,pred_eq,lane_eq,ih]

def ok (m : Nat) (w : Witness) :=
  decide (w.start<336 ∧ w.tail<336 ∧ lane problem.orders w.start=w.route.length+1) &&
    (traceQ m w.start w.route == some w.tail)
theorem ok_eq (m w) : ok m w=verified problem m w := by
  simp only [ok,verified,lane_eq,trace_eq,show problem.n=336 from rfl]
def overlapQ (i j : Nat) := decide (i≠j) &&
  (((opt i).getD default).domain &&& ((opt j).getD default).domain != 0)
theorem overlap_eq (i j : Nat) : overlapQ i j=overlap problem i j := by
  simp only [overlapQ,overlap,opt_eq]
def horn (raw : List Nat) (start : Nat) : Bool :=
  let ns := negatives raw
  match infer ns start (lane problem.orders start-1) with
  | none => false
  | some (r,z) => ok (mask ns) ⟨start,r,z⟩ &&
    match indexQ z start with
    | none => true
    | some i => raw.contains (2*i+1) || ns.any (overlapQ i)
theorem horn_eq (raw start) : horn raw start=hornOK problem index raw start := by
  simp only [horn,hornOK,infer_eq,lane_eq,ok_eq,indexQ_eq,show ∀ i, overlapQ i=overlap problem i from fun i => funext (overlap_eq i)]

  cases hr : inferRoute problem (negatives raw) start (slot problem.orders start - 1) with
  | none => rfl
  | some part =>
    obtain ⟨r,z⟩ := part
    cases hi : index z start <;> rfl


def compact (bans : Nat → Nat) (limit : Nat) (raw : List Nat) (h : Hint) : Bool :=
  match h with
  | .polygon start => horn raw start
  | _ => check problem index bans limit raw h

theorem compact_eq (bans limit raw h) :
    compact bans limit raw h = check problem index bans limit raw h := by
  cases h <;> first | exact horn_eq _ _ | rfl

#print axioms horn_eq
#print axioms compact_eq
end Census.P05FastPaths
