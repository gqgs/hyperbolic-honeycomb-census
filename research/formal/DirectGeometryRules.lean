import trivial_search_upper_rules
import trivial_search_rules

/-! Shared Horn facts for direct geometric branch counting. Every successful
option addition and every contradiction is checked against the original table. -/
namespace Census.DirectGeometry
open TrivialMask PositiveSearch TrivialChain
structure Rule where
  need : Nat
  add : Nat
deriving Inhabited
def Valid (p : Problem) (r : Rule) : Prop :=
  ∀ ids, Subproblem p r.need ids → r.add≠0 ∧ below r.add (mask ids)=true

def execute (db : Nat → Rule) (limit m : Nat) : List Nat → Option Nat
  | [] => some m
  | j::js =>
    let r := db j
    if j<limit ∧ below r.need m=true then
      if r.add=0 then none else execute db limit (m ||| r.add) js
    else execute db limit m js

theorem execute_sound {p : Problem} {db : Nat → Rule} {limit : Nat}
    (prior : ∀ j<limit, Valid p (db j)) (m : Nat) (js : List Nat)
    {ids : List Nat} (h : Subproblem p m ids) :
    ∃ k, execute db limit m js = some k ∧ Subproblem p k ids := by
  induction js generalizing m with
  | nil => exact ⟨m,rfl,h⟩
  | cons j js ih =>
    simp only [execute]
    split
    next someRule =>
      have sub : below (db j).need (mask ids)=true := (below_iff _ _).mpr
        (fun i bit => (below_iff _ _).mp h.2 i ((below_iff _ _).mp someRule.2 i bit))
      obtain ⟨nz,add⟩ := prior j someRule.1 ids ⟨h.1,sub⟩
      rw [if_neg nz]
      exact ih _ ⟨h.1,(below_iff _ _).mpr (fun i bit => by
        rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using bit) with left|right
        · exact (below_iff _ _).mp h.2 i left
        · exact (below_iff _ _).mp add i right)⟩
    next => exact ih m h

inductive Proof where
  | clash (i j x : Nat)
  | walk (w : Witness) (forced : Option Nat)
  | derive (js : List Nat)
deriving Inhabited

def ruleOK (p : Problem) (index : Index) (db : Nat → Rule) (j : Nat) : Proof → Bool
  | .clash i k x => (db j).need.testBit i && (db j).need.testBit k &&
    bad p [i,k] (.clash i k x) && ((db j).add==0)
  | .walk w opt => verified p (db j).need w && (index w.tail w.start == opt) &&
    ((db j).add == opt.elim 0 (fun i => 2^i))
  | .derive js => (execute db j (db j).need js).isNone && ((db j).add==0)

theorem rule_sound {p : Problem} (hc : clean p=true) {index : Index} (rep : Represents p index)
    {db : Nat → Rule} {j : Nat} (prior : ∀ i<j, Valid p (db i)) (e : Proof)
    (ok : ruleOK p index db j e = true) : Valid p (db j) := by
  intro ids sub
  cases e with
  | clash i k x =>
    simp only [ruleOK,Bool.and_eq_true,beq_iff_eq] at ok
    have contains (v : Nat) (hit : (db j).need.testBit v = true) : v∈ids := by
      simpa only [bit_mask,decide_eq_true_eq] using (below_iff _ _).mp sub.2 v hit
    have badSol := illegal_superset hc (ids:=[i,k]) (out:=ids) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|rest
      · exact contains _ ok.1.1.1
      · exact List.mem_singleton.mp rest ▸ contains _ ok.1.1.2) (.clash i k x) ok.1.2
    have good := (List.mem_filter.mp sub.1).2
    simp [good] at badSol
  | walk w forced =>
    simp only [ruleOK,Bool.and_eq_true,beq_iff_eq] at ok
    cases forced with
    | none => exact (TrivialChain.reject hc index rep w ok.1.1 ok.1.2 ids sub).elim
    | some i =>
      rw [ok.2]
      exact ⟨Nat.ne_of_gt (Nat.two_pow_pos i),TrivialChain.force hc index rep w ok.1.1 ok.1.2 ids sub⟩
  | derive js =>
    obtain ⟨k,h,_⟩ := execute_sound prior (db j).need js sub
    simp [ruleOK,h] at ok

theorem rules_sound {p : Problem} (hc : clean p=true) {index : Index} (rep : Represents p index)
    {db : Nat → Rule} {proof : Nat → Proof} {n : Nat}
    (ok : ∀ j<n, ruleOK p index db j (proof j)=true) : ∀ j<n, Valid p (db j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih => exact fun lt => rule_sound hc rep (fun i hi => ih i hi (Nat.lt_trans hi lt)) _ (ok j lt)

#print axioms rules_sound
end Census.DirectGeometry
