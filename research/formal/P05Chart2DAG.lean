import P05Chart2Cut
import P05RelabelCounts
import trivial_search_upper_rules

namespace Census.P05Chart2.DAG
open TrivialMask P05UpperRows TrivialChain TrivialChain.p0_5 TrivialRectangle
attribute [local irreducible] fullSolutions
set_option Elab.async false

structure Key where
  seed : Nat
  top : Nat
deriving Inhabited

def Sound (k : Key) := count problem k.seed ≤ k.top

theorem narrow {a b : Nat} (included : below a b=true) : count problem b ≤ count problem a := by
  apply List.countP_mono_left
  intro ids _ hit
  exact (below_iff _ _).mpr fun i hi =>
    (below_iff _ _).mp hit i ((below_iff _ _).mp included i hi)

def ref (key : Nat → Key) (j seed i : Nat) : Bool :=
  decide (i<j) && below (key i).seed seed

private theorem ref_ok {key j seed i} (known : ∀ i<j, Sound (key i)) (ok : ref key j seed i=true) :
    count problem seed ≤ (key i).top := by
  obtain ⟨lt,inc⟩ := Bool.and_eq_true_iff.mp ok
  exact Nat.le_trans (narrow inc) (known _ (of_decide_eq_true lt))

def rowRefs (key : Nat → Key) (j seed : Nat) : List Nat → List Nat → Option Nat
  | [], [] => some 0
  | i::row, k::ks => if ref key j (2^i ||| seed) k then
      (rowRefs key j seed row ks).map ((key k).top + ·) else none
  | _,_ => none

private theorem rowRefs_ok {key j m} (known : ∀ i<j,Sound (key i)) (row refs : List Nat) (n : Nat)
    (ok : rowRefs key j m row refs=some n) : upperSum problem m row ≤ n := by
  induction row generalizing refs n with
  | nil =>
    cases refs with
    | nil => exact Nat.zero_le n
    | cons => simp [rowRefs] at ok
  | cons i is ih =>
    cases refs with
    | nil => simp [rowRefs] at ok
    | cons k ks =>
      by_cases h : ref key j (2^i ||| m) k=true
      · cases rest : rowRefs key j m is ks with
        | none => simp [rowRefs,h,rest] at ok
        | some v =>
          have total : (key k).top + v=n := by simpa only [rowRefs,h,if_true,rest,Option.map_some,Option.some.injEq] using ok
          rw [←total]
          exact addUpper (ref_ok known h) (ih ks v rest)
      · simp [rowRefs,h] at ok

inductive Rule where
  | dead (option : Nat)
  | clash (a b flag : Nat)
  | missing (w : Witness)
  | close (option : Nat) (w : Witness) (prior : Nat)
  | weaken (prior : Nat)
  | split (rowIndex : Nat) (children : List Nat)
  | finish
deriving Inhabited

def deadOptions := DeadOptions.P05.options ++ DeadOptions.P05.Split.options ++ [9,12,211,222,243,256]

private theorem dead_ok {i : Nat} (hi : i∈deadOptions) : count problem (2^i)=0 := by
  rcases List.mem_append.mp hi with before | last
  · rcases List.mem_append.mp before with one | two
    · exact P05Chart2.absent_zero Nat.testBit_two_pow_self (fun _ a => DeadOptions.P05.excluded a i one)
    · exact P05Chart2.absent_zero Nat.testBit_two_pow_self (fun _ a => DeadOptions.P05.Split.excluded a i two)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Chart9.completions
    · exact P05Relabel.completions_12
    · exact P05Relabel.completions_211
    · exact P05Relabel.completions_222
    · exact P05Relabel.completions_243
    · exact P05Relabel.completions_256

private def fromRef (key : Nat → Key) (j m k top : Nat) :=
  ref key j m k && decide ((key k).top≤top)

private theorem fromRef_ok {key j m k top} (known : ∀ i<j, Sound (key i)) (ok : fromRef key j m k top=true) :
    count problem m≤top := by
  obtain ⟨covered,bound⟩ := Bool.and_eq_true_iff.mp ok
  exact Nat.le_trans (ref_ok known covered) (of_decide_eq_true bound)

def verify (key : Nat → Key) (j : Nat) (r : Rule) :=
  let m := (key j).seed
  let t := (key j).top
  match r with
  | .dead i => decide (i∈deadOptions) && below (2^i) m
  | .clash a b x => clashOK m a b x
  | .missing w => verified problem m w && (index w.tail w.start == none)
  | .close i w k => (verified problem m w && (index w.tail w.start == some i)) && fromRef key j (m ||| 2^i) k t
  | .weaken k => fromRef key j m k t
  | .finish => rowOK problem m && decide (1≤t)
  | .split a ks => (problem.rows[a]?).any fun row => (rowRefs key j m row ks).any fun n => decide (n≤t)

theorem verify_sound {key j} (known : ∀ i<j, Sound (key i)) (r : Rule) (ok : verify key j r=true) :
    Sound (key j) := by
  unfold Sound
  cases r with
  | dead i =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact (zero_weaken (dead_ok (of_decide_eq_true a)) b).le.trans (Nat.zero_le _)
  | clash a b x => exact (clash_zero _ a b x ok).le.trans (Nat.zero_le _)
  | missing w =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact (missing_zero _ w a (beq_iff_eq.mp b)).le.trans (Nat.zero_le _)
  | close i w k =>
    obtain ⟨pre,h⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,hit⟩ := Bool.and_eq_true_iff.mp pre
    exact (close_eq _ i w ok (beq_iff_eq.mp hit)).le.trans (fromRef_ok known h)
  | weaken k => exact fromRef_ok known ok
  | finish =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact (fullUpper good_p0_5 _ a).trans (of_decide_eq_true b)
  | split a ks =>
    cases hr : problem.rows[a]? with
    | none => simp [verify,hr] at ok
    | some row =>
      cases h : rowRefs key j (key j).seed row ks with
      | none => simp [verify,hr,h] at ok
      | some n =>
        have bound : n≤(key j).top := by simpa only [verify,hr,Option.any_some,h,decide_eq_true_eq] using ok
        exact (splitUpper good_p0_5 hr (rowRefs_ok known row ks n h)).trans bound

theorem replay (key : Nat → Key) (limit : Nat) (all : ∀ j<limit, ∃ r, verify key j r=true)
    (j : Nat) (hj : j<limit) : Sound (key j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨r,ok⟩ := all j hj
    exact verify_sound (fun i hi => ih i hi (hi.trans hj)) r ok

/-- A batch of finite proof hints over one contiguous absolute-ID interval. -/
def batch (key : Nat → Key) (rule : Nat → Rule) (start n : Nat) :=
  (List.range n).all fun d => verify key (start+d) (rule d)

def Interval (key : Nat → Key) (start n : Nat) : Prop :=
  ∀ j, start≤j → j<start+n → ∃ r, verify key j r=true

theorem interval_of_batch {key rule start n} (ok : batch key rule start n=true) :
    Interval key start n := by
  intro j lo hi
  have hz : j-start<n := by omega
  refine ⟨rule (j-start),?_⟩
  have v := List.all_eq_true.mp ok (j-start) (List.mem_range.mpr hz)
  simpa only [Nat.add_sub_of_le lo] using v

theorem join {key : Nat → Key} {a n m : Nat} (left : Interval key a n) (right : Interval key (a+n) m) :
    Interval key a (n+m) := by
  intro j lo hi
  by_cases h : j<a+n
  · exact left j lo h
  · exact right j (by omega) (by omega)

/-- Low bits come first. Twelve bits suffice for an original chart or flag.
The row and prior limits are checked independently by the semantics above. -/
def digits (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => z % (2^width) :: digits width n (z >>> width)

def getKey (z : Nat) : Key := ⟨z >>> 8,z % 256⟩

def getWitness (z : Nat) : Witness :=
  ⟨z % 512, digits 10 ((z >>> 18) % 8) (z >>> 21), (z >>> 9) % 512⟩

def getRule (arity : Nat) (z : Nat) : Rule :=
  let body := z >>> 3
  match z % 8 with
  | 0 => .dead body
  | 1 => .clash (body%1024) ((body >>> 10)%1024) (body >>> 20)
  | 2 => .missing (getWitness body)
  | 3 => .close (body%1024) (getWitness (body >>> (10+arity))) ((body >>> 10) % (2^arity))
  | 4 => .weaken body
  | 5 => .split (body%32) (digits arity ((body >>> 5)%64) (body >>> 11))
  | _ => .finish

def field (width word i : Nat) : Nat :=
  (word >>> (width*i)) % (2^width)

theorem root {key : Nat → Key} {last : Nat} (coverage : Interval key 0 (last+1)) :
    Sound (key last) :=
  replay key (last+1) (fun j hi => coverage j (Nat.zero_le _) (by simpa only [Nat.zero_add] using hi)) last (Nat.lt_succ_self _)

theorem finishRoot {key : Nat → Key} {last m n : Nat} (coverage : Interval key 0 (last+1))
    (seed : (key last).seed=m) (top : (key last).top=n) : count problem m≤n := by
  subst m
  subst n
  exact @root key last coverage

#print axioms root
#print axioms replay
end Census.P05Chart2.DAG
