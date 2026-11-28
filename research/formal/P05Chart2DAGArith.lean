import P05Chart2DAGFast

namespace Census.P05Chart2.DAG.Fast
open TrivialMask PositiveSearch TrivialChain TrivialChain.p0_5 P05UpperRows

/-- Powers, division and remainder are kernel primitives.  These definitions
retain the original option table and the certified original polygon index. -/
def bit (m i : Nat) : Bool := decide (m / 2^i % 2=1)
def lane (m i : Nat) := (m / 2^(9*i)) % 512

private theorem bit_eq (m i : Nat) : bit m i=m.testBit i := Nat.testBit_eq_decide_div_mod_eq.symm
private theorem lane_eq (m i : Nat) : lane m i=slot m i := by
  simp only [lane,slot,Nat.shiftRight_eq_div_pow]

def next (i x : Nat) : Option Nat := do
  let p ← problem.options[i]?
  if x < problem.n && bit p.domain x then some (lane p.value x) else none

private theorem next_eq (i x : Nat) : next i x=prediction problem i x := by
  simp only [next,prediction,bit_eq,lane_eq]

def walk (m x : Nat) : List Nat → Option Nat
  | [] => some x
  | i::tail => do
    if !bit m i then none else
      let y ← next i x
      walk m (lane problem.s₁ y) tail

private theorem walk_eq (m x : Nat) (route : List Nat) : walk m x route=TrivialChain.trace problem m x route := by
  induction route generalizing x with
  | nil => rfl
  | cons i is ih => simp only [walk,TrivialChain.trace,bit_eq,next_eq,lane_eq,ih]

def valid (m : Nat) (w : Witness) :=
  decide (w.start < problem.n ∧ w.tail < problem.n ∧ lane problem.orders w.start=w.route.length+1) &&
    (walk m w.start w.route == some w.tail)

private theorem valid_eq (m w) : valid m w=verified problem m w := by
  simp only [valid,verified,lane_eq,walk_eq]

def finalChart (x z : Nat) : Option Nat :=
  let a := entries[x/16]!.getD (x%16) 0
  let v := (a / 2^(10*z)) % 1024
  if v=0 then none else some (v-1)

private theorem finalChart_eq (x z : Nat) : finalChart x z=index x z := by
  simp only [finalChart,index,readIndex,Nat.shiftRight_eq_div_pow]

def put (m k : Nat) := 2^k * (2 * (m / 2^(k+1)) + 1) + m % 2^k

private theorem put_bit (m k j : Nat) :
    (put m k).testBit j = (decide (k=j) || m.testBit j) := by
  rw [put,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt m (Nat.two_pow_pos k))]
  by_cases low : j < k
  · simp [low,(Nat.ne_of_gt low)]
  · rw [if_neg low]
    by_cases same : k = j
    · subst j
      simp [Nat.testBit_zero,Nat.add_mod]
    · let t := j-(k+1)
      have a : j-k=t+1 := by dsimp [t]; omega
      have b : t+(k+1)=j := by dsimp [t]; omega
      rw [a,Nat.testBit_succ]
      have div (z : Nat) : (2*z+1)/2 = z := by omega
      simp [div,Nat.testBit_div_two_pow,b,same]

private theorem put_eq (m i : Nat) : put m i = m ||| 2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [put_bit,Nat.testBit_or,Nat.testBit_two_pow]
  simp [Bool.or_comm]

def check (key : Nat → Key) (j : Nat) (r : Rule) :=
  let m := (key j).seed
  match r with
  | .missing w => valid m w && (finalChart w.tail w.start == none)
  | .close i w k =>
    (valid m w && (finalChart w.tail w.start == some i)) &&
    ((decide (k<j) && below (key k).seed (put m i)) && decide ((key k).top ≤ (key j).top))
  | _ => verify key j r

theorem check_eq (key j r) : check key j r=verify key j r := by
  cases r <;> first | rfl | (simp only [check,verify,valid_eq,finalChart_eq,put_eq] <;> rfl)

def batchCheck (key : Nat → Key) (rule : Nat → Rule) (start n : Nat) :=
  (List.range n).all fun d => check key (start+d) (rule d)

theorem interval {key rule start n} (ok : batchCheck key rule start n=true) : Interval key start n := by
  apply interval_of_batch (rule:=rule)
  simpa only [batchCheck,check_eq,batch] using ok
theorem finishAt {key : Nat → Key} {k stop m n : Nat} (coverage : Interval key 0 stop)
    (bound : k<stop) (seed : (key k).seed=m) (top : (key k).top=n) :
    count problem m≤n := by
  subst m
  subst n
  exact @replay key stop (fun i hi => coverage i (Nat.zero_le _) (by simpa only [Nat.zero_add] using hi)) k bound

#print axioms finishAt
#print axioms interval
end Census.P05Chart2.DAG.Fast
