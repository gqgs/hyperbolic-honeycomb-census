import Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! A finite weighted obstruction for assembled endpoint maps.  All data
(the chart options, polygon orders, and projected graph) are checked again
against each concrete `Census.Problem`. -/
namespace Census.OppositeBalance

open Finset

structure Graph where
  weight : Nat → Nat → Int
  potential : Nat → Int
  next : Nat → List Nat

structure Data where
  graph : Graph
  projection : Nat

def Data.q (b : Data) (x : Nat) : Nat := slot b.projection x

def charge (p : Problem) (b : Data) (v x : Nat) : Int :=
  b.graph.weight (b.q x) (b.q (step p v x)) + b.graph.potential (b.q x)

def goodAt (p : Problem) (b : Data) (d v x : Nat) : Bool :=
  if d.testBit x then
    decide (step p v x < p.n) && (b.graph.next (b.q x)).contains (b.q (step p v x))
  else slot v x == 0

def localCharge (p : Problem) (b : Data) (d v x : Nat) : Int :=
  if d.testBit x then charge p b v x else 0

def good (p : Problem) (b : Data) (d v : Nat) : Bool :=
  (List.range p.n).all (goodAt p b d v) &&
  decide ((∑ x ∈ range p.n, localCharge p b d v x) = 0)

private theorem slot_or (a b x : Nat) :
    slot (a ||| b) x = slot a x ||| slot b x := by
  unfold slot
  rw [Nat.shiftRight_or_distrib]
  exact Nat.or_mod_two_pow (n := 9)


/-- Two base-512 lanes at distinct indices have disjoint bit positions. -/
private theorem lane_away (y i x : Nat) (hy : y < 2^9) (hne : x ≠ i) :
    slot (y <<< (9*i)) x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (((y <<< (9*i)) >>> (9*x)) % 2^9).testBit j = (0 : Nat).testBit j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases hj : j < 9
  · by_cases hxi : x < i
    · have hlt : ¬9*i ≤ 9*x+j := by omega
      simp [hlt]
    · have hpow : 9 ≤ 9*x+j-9*i := by omega
      have small := Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) hpow))
      simp [small]
  · simp [hj]

private def domainCode : List Nat → Nat
  | [] => 0
  | i::is => (2^i) ||| domainCode is

private def valueCode (v : Nat) : List Nat → Nat
  | [] => 0
  | i::is => ((slot v i) <<< (9*i)) ||| valueCode v is

private theorem domainCode_bit (xs : List Nat) (x : Nat) :
    (domainCode xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [domainCode]
  | cons i is ih =>
    simp only [domainCode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons,ih]
    rw [@eq_comm Nat i x]

private theorem valueCode_away (xs : List Nat) (v x : Nat) (hx : x ∉ xs) :
    slot (valueCode v xs) x = 0 := by
  induction xs with
  | nil => simp [valueCode,slot]
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at hx
    have hy : slot v i < 2^9 := Nat.mod_lt _ (by decide)
    simp only [valueCode,slot_or,lane_away _ _ _ hy hx.1,ih hx.2,Nat.zero_or]

/-- The proposed sparse support is untrusted. Both complete packed words
are checked against it before using the shorter sum. -/
def sparse (p : Problem) (b : Data) (d v : Nat) (xs : List Nat) : Bool :=
  d == domainCode xs && v == valueCode v xs &&
  xs.all (fun x => decide (x < p.n) && goodAt p b d v x) &&
  decide ((∑ x ∈ xs.toFinset, localCharge p b d v x) = 0)

theorem sparse_sound (p : Problem) (b : Data) (d v : Nat) (xs : List Nat)
    (cert : sparse p b d v xs = true) : good p b d v = true := by
  change (_ && _ && xs.all _ && decide (_ = 0)) = true at cert
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨hd,hv⟩,hxs⟩,hsum⟩ := cert
  have off (x : Nat) (h : x ∉ xs) : d.testBit x = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    exact h ((domainCode_bit xs x).mp ((congrArg (fun n : Nat => n.testBit x) hd).symm.trans hb))
  simp only [good,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine ⟨?_,?_⟩
  · intro x hx
    by_cases h : x ∈ xs
    · exact (hxs x h).2
    · have hzero : slot v x = 0 := by
        conv_lhs => rw [hv]
        exact valueCode_away xs v x h
      simp [goodAt,off x h,hzero]
  · have subset : xs.toFinset ⊆ range p.n := fun x hx =>
      mem_range.mpr (hxs x (List.mem_toFinset.mp hx)).1
    calc
      _ = ∑ x ∈ xs.toFinset, localCharge p b d v x := by
        symm
        apply sum_subset subset
        intro x _ h
        simp [localCharge,off x (fun h' => h (List.mem_toFinset.mpr h'))]
      _ = 0 := hsum

private theorem good_zero (p : Problem) (b : Data) : good p b 0 0 = true := by
  simp [good,goodAt,localCharge,slot]

private theorem good_merge (p : Problem) (b : Data) (d v f w : Nat)
    (h : d &&& f = 0) (hv : good p b d v = true) (hw : good p b f w = true) :
    good p b (d ||| f) (v ||| w) = true := by
  simp only [good,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hv hw ⊢
  have no (x : Nat) (hd : d.testBit x = true) : f.testBit x = false := by
    have z := congrArg (fun t : Nat => t.testBit x) h
    simpa [hd] using z
  have casesAt (x : Nat) (hx : x < p.n) :
      goodAt p b (d ||| f) (v ||| w) x = true ∧
      localCharge p b (d ||| f) (v ||| w) x =
        localCharge p b d v x + localCharge p b f w x := by
    have a := hv.1 x hx
    have c := hw.1 x hx
    cases hd : d.testBit x <;> cases hf : f.testBit x
    · simp [goodAt,hd] at a
      simp [goodAt,hf] at c
      simp [goodAt,localCharge,hd,hf,slot_or,a,c]
    · simp [goodAt,hd] at a
      simpa [goodAt,localCharge,charge,step,hd,hf,slot_or,a] using c
    · simp [goodAt,hf] at c
      simpa [goodAt,localCharge,charge,step,hd,hf,slot_or,c] using a
    · simp [no x hd] at hf
  refine ⟨fun x hx => (casesAt x hx).1,?_⟩
  calc
    _ = ∑ x ∈ range p.n, (localCharge p b d v x + localCharge p b f w x) :=
      sum_congr rfl fun x hx => (casesAt x (mem_range.mp hx)).2
    _ = 0 := by rw [sum_add_distrib,hv.2,hw.2,add_zero]

private theorem assembled_good (p : Problem) (b : Data)
    (cert : ∀ (i : Nat) (a : Side), p.options[i]? = some a → good p b a.domain a.value = true)
    (ids : List Nat) (e : Nat) (he : assembled p ids = some e) :
    good p b (2^p.n-1) e = true := by
  have aux (s : Option (Nat × Nat)) (l : List Nat)
      (hs : ∀ z ∈ s, good p b z.1 z.2 = true) :
      ∀ z ∈ l.foldl (place p) s, good p b z.1 z.2 = true := by
    induction l generalizing s with
    | nil => exact hs
    | cons i l ih =>
      apply ih
      intro z hz
      cases s with
      | none => simp [place] at hz
      | some v =>
        obtain ⟨d,t⟩ := v
        cases ha : p.options[i]? with
        | none => simp [place,ha] at hz
        | some a =>
          by_cases hd : d &&& a.domain = 0
          · simp [place,ha,hd] at hz
            subst z
            exact good_merge _ _ _ _ _ _ hd (hs (d,t) rfl) (cert i a ha)
          · simp [place,ha,hd] at hz
  have h := aux (some (0,0)) ids (by simpa using good_zero p b)
  cases hz : ids.foldl (place p) (some (0,0)) with
  | none => simp [assembled,hz] at he
  | some pair =>
    obtain ⟨d,v⟩ := pair
    have hg := h (d,v) (by simp [hz])
    by_cases hd : d = 2^p.n-1
    · simp [assembled,hz,hd] at he
      subst e
      simpa [hd] using hg
    · simp [assembled,hz,hd] at he


/-- A closed projected walk must have nonpositive total edge weight. Open
walks contribute no constraint at the leaf of this finite verifier. -/
def closed (g : Graph) (root : Nat) : Nat → Nat → Int → Bool
  | 0, y, score => y != root || decide (score ≤ 0)
  | n+1, y, score => (g.next y).all fun z =>
    closed g root n z (score + g.weight y z)

private def travel {S : Type*} (t : S → S) : Nat → S → S
  | 0, x => x
  | k+1, x => travel t k (t x)

private def cost {S : Type*} (t : S → S) (w : S → Int) : Nat → S → Int
  | 0, _ => 0
  | k+1, x => w x + cost t w k (t x)

private theorem closed_sound {S : Type*} (g : Graph) (q : S → Nat) (t : S → S)
    (edge : ∀ x, q (t x) ∈ g.next (q x)) (x : S) (root n : Nat) (score : Int)
    (h : closed g root n (q x) score = true) (returns : q (travel t n x) = root) :
    score + cost t (fun y => g.weight (q y) (q (t y))) n x ≤ 0 := by
  induction n generalizing x score with
  | zero =>
    change q x = root at returns
    simpa [closed,returns,cost] using h
  | succ n ih =>
    have h' := List.all_eq_true.mp h _ (edge x)
    simpa [cost,Int.add_assoc] using ih (t x) _ h' returns

private theorem travel_add {S : Type*} (t : S → S) (a b : Nat) (x : S) :
    travel t (a+b) x = travel t b (travel t a x) := by
  induction a generalizing x with
  | zero => simp [travel]
  | succ a ih => simpa only [Nat.succ_add,travel] using ih (t x)

private theorem cost_add {S : Type*} (t : S → S) (w : S → Int) (a b : Nat) (x : S) :
    cost t w (a+b) x = cost t w a x + cost t w b (travel t a x) := by
  induction a generalizing x with
  | zero => simp [cost,travel]
  | succ a ih => simp only [Nat.succ_add,cost,travel,ih,Int.add_assoc]

private theorem repeat_period {S : Type*} (t : S → S) (w : S → Int)
    (x : S) (k : Nat) (ret : travel t k x = x) (bound : cost t w k x ≤ 0) (m : Nat) :
    travel t (m*k) x = x ∧ cost t w (m*k) x ≤ 0 := by
  induction m with
  | zero => simp [travel,cost]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm,travel_add,cost_add,ret]
    exact ⟨ih.1,add_nonpos bound ih.2⟩

/-- On a finite state set, a common return time makes the step map a
permutation. Summing a fixed-length path cost over starts then gives that
length times the sum of the single-step weights. -/
private theorem weight_nonpos {S : Type*} [Fintype S] (t : S → S) (w : S → Int)
    (h : ∀ x, travel t 12 x = x ∧ cost t w 12 x ≤ 0) : ∑ x, w x ≤ 0 := by
  let T : Equiv.Perm S := {
    toFun := t
    invFun := travel t 11
    left_inv := fun x => (h x).1
    right_inv := fun x => by
      have hh := travel_add t 11 1 x
      simpa [travel] using (hh.symm.trans ((h x).1)) }
  have totals (n : Nat) : (∑ x, cost t w n x) = (n : Int) * ∑ x, w x := by
    induction n with
    | zero => simp [cost]
    | succ n ih =>
      have reindex : (∑ x, cost t w n (t x)) = ∑ x, cost t w n x :=
        Equiv.sum_comp T _
      simp only [cost,sum_add_distrib,reindex,ih,Nat.cast_succ,add_mul,one_mul,add_comm]
  have hn : (∑ x, cost t w 12 x) ≤ 0 := sum_nonpos fun x _ => (h x).2
  rw [totals] at hn
  change (12 : Int) * _ ≤ 0 at hn
  omega

/-- It is enough to check every side separately, and a finite projected
walk graph of polygon orders 3, 4 and 6. This excludes all endpoint lists,
even those outside the row-selection tree. -/
theorem no_valid (p : Problem) (b : Data)
    (sides : ∀ (i : Nat) (a : Side), p.options[i]? = some a → good p b a.domain a.value = true)
    (period : ∀ x : Fin p.n, slot p.orders x = 3 ∨ slot p.orders x = 4 ∨ slot p.orders x = 6)
    (cycles : ∀ x : Fin p.n, closed b.graph (b.q x) (slot p.orders x) (b.q x) 0 = true)
    (negative : (∑ x ∈ range p.n, b.graph.potential (b.q x)) < 0)
    (ids : List Nat) : valid p ids = false := by
  cases he : assembled p ids with
  | none => simp [valid,he]
  | some e =>
    simp only [valid,he]
    by_contra hv
    have hv' : validEnd p e = true := by simpa using hv
    have hg := assembled_good p b sides ids e he
    simp only [good,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hg
    have edge (x : Fin p.n) : step p e x < p.n ∧
        b.q (step p e x) ∈ b.graph.next (b.q x) := by
      simpa [goodAt,x.isLt] using hg.1 x x.isLt
    let t (x : Fin p.n) : Fin p.n := ⟨step p e x,(edge x).1⟩
    let q (x : Fin p.n) := b.q x.val
    let w (x : Fin p.n) := b.graph.weight (q x) (q (t x))
    have tw (n : Nat) (x : Fin p.n) : (travel t n x).val = walk p e n x := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih => exact ih (t x)
    have returns (x : Fin p.n) : travel t (slot p.orders x) x = x := by
      apply Fin.ext
      rw [tw]
      have hx := List.all_eq_true.mp hv' x.val (List.mem_range.mpr x.isLt)
      simp only [Bool.and_eq_true,beq_iff_eq] at hx
      exact hx.2
    have all12 (x : Fin p.n) : travel t 12 x = x ∧ cost t w 12 x ≤ 0 := by
      have r := returns x
      have bound : cost t w (slot p.orders x) x ≤ 0 := by
        simpa [w] using closed_sound b.graph q t (fun z => (edge z).2) x (q x) _
          0 (cycles x) (congrArg q r)
      rcases period x with hk | hk | hk
      · exact (by simpa only [hk] using repeat_period t w x _ r bound 4)
      · exact (by simpa only [hk] using repeat_period t w x _ r bound 3)
      · exact (by simpa only [hk] using repeat_period t w x _ r bound 2)
    have hw := weight_nonpos t w all12
    have hp : (∑ x : Fin p.n, b.graph.potential (q x)) < 0 := by
      exact (Fin.sum_univ_eq_sum_range (fun x => b.graph.potential (b.q x)) _).trans_lt negative
    have hz : (∑ x : Fin p.n, (w x + b.graph.potential (q x))) = 0 := by
      change (∑ x : Fin p.n, charge p b e x.val) = 0
      rw [Fin.sum_univ_eq_sum_range]
      calc
        _ = ∑ x ∈ range p.n, localCharge p b (2^p.n-1) e x :=
          sum_congr rfl fun x hx => by simp [localCharge,mem_range.mp hx]
        _ = 0 := hg.2
    rw [sum_add_distrib] at hz
    linarith

theorem no_solutions (p : Problem) (h : ∀ ids, valid p ids = false) :
    (fullSolutions p).length = 0 := by
  simp [fullSolutions,h]

#print axioms no_valid
end Census.OppositeBalance

