import Tables
import EndpointContinuation
import Mathlib.Tactic.FinCases

/-! Exact passage from the packed endpoint validator to the reversible state
component of a right-frame continuation. Frame shifts must be supplied by
the geometric construction; the polygon identity is at the recorded order. -/
namespace Census.EndpointRegister

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Fixed rank 1, 2, and 3 words have no endpoint choices. For every flag,
verify their ranges, involutions, and the nonconsecutive rank 1/3 square. -/
def wordOK (p : Problem) (v : Nat) : Bool :=
  (List.range p.n).all fun x => decide (slot v x < p.n) && (slot v (slot v x) == x)

def fixedOK (p : Problem) : Bool :=
  wordOK p p.s₁ && wordOK p p.s₂ && wordOK p p.s₃ &&
    (List.range p.n).all (fun x => slot p.s₁ (slot p.s₃ x) == slot p.s₃ (slot p.s₁ x))

private def batch0 : List Problem := [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5]
private theorem ok0 : batch0.all fixedOK = true := by decide +kernel

private def batch1 : List Problem := [p1_0,p1_1,p1_2,p1_3,p1_4]
private theorem ok1 : batch1.all fixedOK = true := by decide +kernel

private def batch2 : List Problem := [p2_0,p2_1,p2_2,p2_3,p2_4,p2_5]
private theorem ok2 : batch2.all fixedOK = true := by decide +kernel

private def batch3 : List Problem := [p3_0,p3_1,p3_2,p3_3]
private theorem ok3 : batch3.all fixedOK = true := by decide +kernel

private def batch4 : List Problem := [p3_4,p3_5,p3_6,p3_7]
private theorem ok4 : batch4.all fixedOK = true := by decide +kernel

private def batch5 : List Problem := [p3_8,p3_9,p3_10]
private theorem ok5 : batch5.all fixedOK = true := by decide +kernel

private def batch6 : List Problem := [p3_11,p3_12,p3_13,p3_14]
private theorem ok6 : batch6.all fixedOK = true := by decide +kernel

private def batch7 : List Problem := [p3_15]
private theorem ok7 : batch7.all fixedOK = true := by decide +kernel

private def batch8 : List Problem := [p4_0,p5_0]
private theorem ok8 : batch8.all fixedOK = true := by decide +kernel

/-- The 35 literal table entries in the finite census, in their archive order. -/
def suppliedTables : List Problem := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8

theorem supplied_count : suppliedTables.length = 35 := by decide +kernel

theorem supplied_fixed : suppliedTables.all fixedOK = true := by
  simp only [suppliedTables,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,Bool.and_self]

structure Accepted (p : Problem) (e : Nat) : Prop where
  fixed : fixedOK p = true
  endpoint : validEnd p e = true

theorem of_table {p : Problem} {e : Nat} (hp : p ∈ suppliedTables)
    (he : validEnd p e = true) : Accepted p e :=
  ⟨List.all_eq_true.mp supplied_fixed p hp,he⟩

theorem of_valid {p : Problem} (hp : p ∈ suppliedTables) {ids : List Nat}
    (h : valid p ids = true) : ∃ e, assembled p ids = some e ∧ Accepted p e := by
  cases he : assembled p ids with
  | none => simp [valid,he] at h
  | some e => exact ⟨e,rfl,of_table hp (by simpa [valid,he] using h)⟩

private structure EndFacts (p : Problem) (e x : Nat) : Prop where
  bound : slot e x < p.n
  back : slot e (slot e x) = x
  tag : slot p.tags x = slot p.tags (slot e x)
  square2 : slot e (slot p.s₂ x) = slot p.s₂ (slot e x)
  square3 : slot e (slot p.s₃ x) = slot p.s₃ (slot e x)
  polygon : walk p e (slot p.orders x) x = x

private theorem endFacts {p : Problem} {e : Nat} (a : Accepted p e) (x : Fin p.n) :
    EndFacts p e x := by
  have h := List.all_eq_true.mp a.endpoint x.val (List.mem_range.mpr x.isLt)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hb,hr⟩,ht⟩,h₂⟩,h₃⟩,hf⟩ := h
  exact ⟨hb,hr,ht,h₂,h₃,hf⟩

private theorem wordFacts {p : Problem} {v : Nat} (h : wordOK p v = true)
    (x : Fin p.n) : slot v x < p.n ∧ slot v (slot v x) = x.val := by
  simpa using List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt)

def word (p : Problem) (e : Nat) (r : Fin 4) : Nat :=
  match r.val with
  | 0 => e
  | 1 => p.s₁
  | 2 => p.s₂
  | _ => p.s₃

namespace Accepted
variable {p : Problem} {e : Nat} (a : Accepted p e)
include a

private theorem rankFacts (r : Fin 4) (x : Fin p.n) :
    slot (word p e r) x < p.n ∧ slot (word p e r) (slot (word p e r) x) = x.val := by
  have h := a.fixed
  simp only [fixedOK,Bool.and_eq_true] at h
  fin_cases r
  · exact ⟨(endFacts a x).bound,(endFacts a x).back⟩
  · exact wordFacts h.1.1.1 x
  · exact wordFacts h.1.1.2 x
  · exact wordFacts h.1.2 x

def rank (r : Fin 4) (x : Fin p.n) : Fin p.n :=
  ⟨slot (word p e r) x,(a.rankFacts r x).1⟩

theorem rank_back (r : Fin 4) : Function.Involutive (a.rank r) :=
  fun x => Fin.ext (a.rankFacts r x).2

theorem preserves_tag (x : Fin p.n) : slot p.tags x = slot p.tags (a.rank 0 x) :=
  (endFacts a x).tag

theorem commute02 : Function.Commute (a.rank 0) (a.rank 2) :=
  fun x => Fin.ext (endFacts a x).square2

theorem commute03 : Function.Commute (a.rank 0) (a.rank 3) :=
  fun x => Fin.ext (endFacts a x).square3

theorem commute13 : Function.Commute (a.rank 1) (a.rank 3) := by
  intro x
  have h := a.fixed
  simp only [fixedOK,Bool.and_eq_true] at h
  exact Fin.ext (beq_iff_eq.mp (List.all_eq_true.mp h.2 x.val (List.mem_range.mpr x.isLt)))

def faceStep (x : Fin p.n) : Fin p.n := a.rank 1 (a.rank 0 x)

private theorem iterate_face (n : Nat) (x : Fin p.n) :
    (a.faceStep^[n] x).val = walk p e n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (a.faceStep x)

/-- The state returns after the supplied polygon order; this permits a
shorter period in a quotient flag system. -/
theorem polygon_return (x : Fin p.n) : a.faceStep^[slot p.orders x] x = x :=
  Fin.ext ((a.iterate_face _ x).trans (endFacts a x).polygon)

/-- Install actual frame shifts after proving that the reverse shift at
the adjacent state is the inverse. -/
def withShifts {G : Type*} [Group G] (shift : Fin 4 → Fin p.n → G)
    (reverse : ∀ r x, shift r (a.rank r x) = (shift r x)⁻¹) :
    EndpointContinuation.System (Fin p.n) (Fin 4) G where
  next := a.rank
  shift := shift
  reverseState := a.rank_back
  reverseFrame r x := by rw [reverse r x,mul_inv_cancel]

end Accepted
#print axioms supplied_fixed
#print axioms of_valid
#print axioms Accepted.commute02
#print axioms Accepted.commute03
#print axioms Accepted.commute13
#print axioms Accepted.polygon_return
#print axioms Accepted.withShifts
end Census.EndpointRegister
