import P05Chart2DAGArith
namespace Census.P05Chart2.DAG.Lane
open TrivialChain TrivialChain.p0_5 TrivialMask PositiveSearch P05UpperRows
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option Elab.async false

/-- A numerically indexed copy of the original partial involutions. The single
certificate for the lookup gives equality of each domain and each packed lane. -/
def ok (get : Nat → Side) (i : Nat) : Bool :=
  (problem.options[i]?).any fun s => (get i).domain==s.domain && (get i).value==s.value

def Good (get : Nat → Side) := ∀ i, i<problem.options.size → ok get i=true

def next (get : Nat → Side) (i x : Nat) : Option Nat :=
  if i<528 then
    let a := get i
    if x<problem.n && Fast.bit a.domain x then some (Fast.lane a.value x) else none
  else none

theorem next_eq {get} (good : Good get) (i x) : next get i x=Fast.next i x := by
  have size : problem.options.size=528 := by decide +kernel
  by_cases hi : i<528
  · have bounded : i<problem.options.size := size.symm ▸ hi
    have h := good i bounded
    have se : problem.options[i]?=some (problem.options[i]'bounded) := getElem?_pos problem.options i bounded
    simp [ok,se] at h
    simp [next,Fast.next,hi,se,h.1,h.2]
  · have he : problem.options[i]?=none := getElem?_neg _ _ (by simpa [size] using hi)
    simp [next,Fast.next,he,hi]

def walk (get : Nat → Side) (m x : Nat) : List Nat → Option Nat
  | [] => some x
  | i::tail => do
    if !Fast.bit m i then none else
      let y ← next get i x
      walk get m (Fast.lane problem.s₁ y) tail

private theorem walk_eq {get} (good : Good get) (m x route) : walk get m x route=Fast.walk m x route := by
  induction route generalizing x with
  | nil => rfl
  | cons i is ih => simp only [walk,Fast.walk,next_eq good,ih]

def valid (get : Nat → Side) (m : Nat) (w : Witness) :=
  decide (w.start<problem.n ∧ w.tail<problem.n ∧ Fast.lane problem.orders w.start=w.route.length+1) &&
    (walk get m w.start w.route == some w.tail)

private theorem valid_eq {get} (good : Good get) (m w) : valid get m w=Fast.valid m w := by
  simp only [valid,Fast.valid,walk_eq good]

def test (get : Nat → Side) (key : Nat → Key) (j : Nat) (r : Rule) :=
  let m := (key j).seed
  match r with
  | .missing w => valid get m w && (Fast.finalChart w.tail w.start == none)
  | .close i w k =>
    (valid get m w && (Fast.finalChart w.tail w.start == some i)) &&
    ((decide (k<j) && below (key k).seed (Fast.put m i)) && decide ((key k).top ≤ (key j).top))
  | _ => Fast.check key j r

theorem test_eq {get} (good : Good get) (key j r) : test get key j r=Fast.check key j r := by
  cases r <;> first | rfl | simp only [test,Fast.check,valid_eq good]

def batch (get : Nat → Side) (key : Nat → Key) (rule : Nat → Rule) (start n : Nat) :=
  (List.range n).all fun d => test get key (start+d) (rule d)

theorem interval {get} (good : Good get) {key rule start n} (h : batch get key rule start n=true) :
    Interval key start n := by
  apply Fast.interval (rule:=rule)
  simpa only [batch,test_eq good,Fast.batchCheck] using h
#print axioms interval
end Census.P05Chart2.DAG.Lane
