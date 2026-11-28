import EndpointPartition

/-! The meaning of the auxiliary variables used by the polygon SAT
encoding. A selector is an actual successful packed, disjoint assembly. -/
namespace Census.SelectorCNF
open PositiveSearch EndpointPartition

def selectedRow (p : Problem) (x : Nat) : List Nat :=
  (List.range p.options.size).filter (active p x)

def target (p : Problem) (i x : Nat) :=
  slot p.s₁ (slot (p.options[i]?.getD default).value x)

def order (p : Problem) (x : Nat) := slot p.orders x

/-- Ambient flag bounds and a constant polygon size on each supported
transition. This finite input condition covers every selected option. -/
def coherent (p : Problem) := (List.range p.n).all fun x =>
  (selectedRow p x).all fun i => let y := target p i x
    decide (y < p.n ∧ order p y = order p x)

structure Model (p : Problem) (ids : List Nat) (e : Nat) : Prop where
  clean : PositiveSearch.clean p = true
  regular : coherent p = true
  assembly : assembled p ids = some e
  closes : validEnd p e = true

theorem model_of_valid {p : Problem} {ids : List Nat} (cl : clean p = true)
    (co : coherent p = true) (hv : valid p ids = true) : ∃ e, Model p ids e := by
  cases h : assembled p ids with
  | none => simp [valid,h] at hv
  | some e => exact ⟨e,cl,co,h,by simpa [valid,h] using hv⟩

variable {p : Problem} {ids : List Nat} {e : Nat} (m : Model p ids e)
include m

private theorem oneSelected {x : Nat} (hx : x < p.n) :
    ∃ i, ids.filter (active p x) = [i] := by
  have count := (of_assembly p ids e m.assembly).count x
  have one : (ids.filter (active p x)).length = 1 := by
    simpa [List.countP_eq_length_filter,hx] using count
  cases hh : ids.filter (active p x) with
  | nil => simp [hh] at one
  | cons i t =>
    have : t = [] := by simpa [hh] using one
    exact ⟨i,by rw [this]⟩

theorem rowHit {x : Nat} (hx : x < p.n) : ∃ i ∈ selectedRow p x, i ∈ ids := by
  obtain ⟨i,eq⟩ := oneSelected m hx
  have both := List.mem_filter.mp (eq ▸ (by simp : i ∈ [i]))
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr ((of_assembly p ids e m.assembly).bounds _ both.1),both.2⟩,both.1⟩

theorem rowUnique {x i j : Nat} (hx : x < p.n) (a : i ∈ selectedRow p x) (b : j ∈ selectedRow p x)
    (hi : i ∈ ids) (hj : j ∈ ids) : i=j := by
  obtain ⟨s,eq⟩ := oneSelected m hx
  have ai : i ∈ ids.filter (active p x) := List.mem_filter.mpr ⟨hi,(List.mem_filter.mp a).2⟩
  have bj : j ∈ ids.filter (active p x) := List.mem_filter.mpr ⟨hj,(List.mem_filter.mp b).2⟩
  rw [eq] at ai bj
  exact (List.mem_singleton.mp ai).trans (List.mem_singleton.mp bj).symm

theorem chosenStep {x i : Nat} (hx : x < p.n) (row : i ∈ selectedRow p x) (hi : i ∈ ids) :
    step p e x = target p i x := by
  obtain ⟨bound,bit⟩ := List.mem_filter.mp row
  have h := List.mem_range.mp bound
  let a := p.options[i]
  have ha : p.options[i]? = some a := Array.getElem?_eq_getElem h
  have lane := installed_lane m.clean m.assembly hi hx ha (by simpa [active,ha] using bit)
  simp [step,target,ha,lane]

theorem step_order {x : Nat} (hx : x < p.n) : step p e x < p.n ∧ order p (step p e x) = order p x := by
  obtain ⟨i,hr,hi⟩ := rowHit m hx
  rw [chosenStep m hx hr hi]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp m.regular x (List.mem_range.mpr hx)) i hr)

theorem walk_order (n : Nat) {x : Nat} (hx : x < p.n) :
    walk p e n x < p.n ∧ order p (walk p e n x) = order p x := by
  induction n generalizing x with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    have hs := step_order m hx
    have ht := ih hs.1
    exact ⟨ht.1,ht.2.trans hs.2⟩

theorem polygon {x : Nat} (hx : x < p.n) : walk p e (order p x) x = x := by
  have h := List.all_eq_true.mp m.closes x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact h.2

def Half (p : Problem) (e x y : Nat) : Prop :=
  x < p.n ∧ (order p x = 4 ∨ order p x = 6) ∧ walk p e (order p x / 2) x = y
instance (p : Problem) (e x y : Nat) : Decidable (Half p e x y) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem half_symm {x y : Nat} (pair : Half p e x y) : Half p e y x := by
  obtain ⟨hx,even,rfl⟩ := pair
  have hy := walk_order m (order p x / 2) hx
  refine ⟨hy.1,?_ ,?_⟩
  · rw [hy.2]; exact even
  rw [hy.2]
  have endAt := polygon m hx
  rcases even with h|h <;> rw [h] at endAt ⊢ <;> exact endAt

inductive Base where
  | option (i : Nat)
  | second (x y : Nat)
  | half (lo hi : Nat)
deriving DecidableEq, BEq, Inhabited

def middle (x y : Nat) := Base.half (min x y) (max x y)

def Base.value (ids : List Nat) (p : Problem) (e : Nat) : Base → Bool
  | .option i => decide (i ∈ ids)
  | .second x y => decide (walk p e 2 x = y)
  | .half x y => decide (Half p e x y)

theorem middle_value (x y : Nat) : (middle x y).value ids p e = true ↔ Half p e x y := by
  by_cases h : x ≤ y
  · simp [middle,Nat.min_eq_left h,Nat.max_eq_right h,Base.value]
  · have h' := Nat.le_of_lt (Nat.lt_of_not_ge h)
    simpa [middle,Nat.min_eq_right h',Nat.max_eq_left h',Base.value] using
      (show Half p e y x ↔ Half p e x y from ⟨half_symm m,half_symm m⟩)

inductive Group where
  | row (x : Nat)
  | second (x : Nat)
  | half (x : Nat)
deriving BEq, DecidableEq, Inhabited

def Group.atom : Group → Nat → Base
  | .row _, i => .option i
  | .second x, j => .second x j
  | .half x, j => middle x j

def Group.allows (p : Problem) : Group → Nat → Bool
  | .row x, i => decide (x < p.n ∧ i ∈ selectedRow p x)
  | _, _ => true

theorem group_unique (g : Group) (a b : Nat)
    (ha : g.allows p a = true) (hb : g.allows p b = true)
    (va : (g.atom a).value ids p e = true) (vb : (g.atom b).value ids p e = true) : a=b := by
  cases g with
  | row x =>
    exact rowUnique m (of_decide_eq_true ha).1 (of_decide_eq_true ha).2 (of_decide_eq_true hb).2
      (of_decide_eq_true va) (of_decide_eq_true vb)
  | second x => exact (of_decide_eq_true va).symm.trans (of_decide_eq_true vb)
  | half x => exact ((middle_value m x a).mp va).2.2.symm.trans ((middle_value m x b).mp vb).2.2

end Census.SelectorCNF
