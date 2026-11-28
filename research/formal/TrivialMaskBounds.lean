import TrivialMaskUnordered
import SelectorCNFRules

/-! The upper bound uses just one direction of the CNF translation.
Positive witnesses and the exact-cover antichain turn a negative
projected blocking clause into equality with one recorded option mask. -/
namespace Census.TrivialMask
open EndpointPartition Std.Sat

def rawMasks (p : Problem) : List Nat := (fullSolutions p).map mask

/-- Every bit of a real marking names an option in its supplied table. -/
theorem bit_bounded {p : Problem} {m : Nat} (real : m ∈ rawMasks p)
    {i : Nat} (bit : m.testBit i = true) : i < p.options.size := by
  obtain ⟨ids,hs,rfl⟩ := List.mem_map.mp real
  obtain ⟨_,hv⟩ := List.mem_filter.mp hs
  cases ha : assembled p ids with
  | none => simp [valid,ha] at hv
  | some e => exact (of_assembly p ids e ha).bounds i (by simpa using bit)

/-- Real masks form an antichain under inclusion, even when their
cardinalities of chosen chart options differ because of self-pairings. -/
theorem antichain {p : Problem} (good : Good p) {a b : Nat}
    (ha : a ∈ rawMasks p) (hb : b ∈ rawMasks p) (sub : below a b = true) : a = b := by
  obtain ⟨ids,hs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨src,ht,rfl⟩ := List.mem_map.mp ha
  apply Eq.symm
  apply exact_of_meets good _ hs sub
  intro r hr
  obtain ⟨i,one⟩ := one_hit good ht hr
  exact ⟨i,List.mem_filter.mp (show i ∈ r.filter (mask src).testBit by simp [one])⟩

/-- Completeness modulo subset cannot identify two complete exact covers;
combined with positive witnesses and list distinctness it yields a
permutation, preserving raw multiplicity without fixing an output order. -/
theorem permutation_of_cover {p : Problem} (good : Good p) (listed : List Nat)
    (distinct : listed.Nodup) (positive : ∀ m ∈ listed, m ∈ rawMasks p)
    (cover : ∀ m ∈ rawMasks p, ∃ b ∈ listed, below b m = true) :
    (rawMasks p).Perm listed := by
  have same (m : Nat) : m ∈ rawMasks p ↔ m ∈ listed := by
    refine ⟨fun hm => ?_,positive m⟩
    obtain ⟨b,hb,sub⟩ := cover m hm
    exact antichain good (positive b hb) hm sub ▸ hb
  apply List.perm_iff_count.mpr
  intro m
  have nd : (rawMasks p).Nodup := masks_nodup p good
  rw [nd.count,distinct.count]
  simp [same m]

theorem length_of_cover {p : Problem} (good : Good p) (listed : List Nat)
    (distinct : listed.Nodup) (positive : ∀ m ∈ listed, m ∈ rawMasks p)
    (cover : ∀ m ∈ rawMasks p, ∃ b ∈ listed, below b m = true) :
    (fullSolutions p).length = listed.length := by
  simpa [rawMasks] using (permutation_of_cover good listed distinct positive cover).length_eq

/-- One all-negative selector clause. No auxiliary variable is included. -/
def negativeClause (options m : Nat) : CNF.Clause Nat :=
  ((List.range options).filter m.testBit).map fun i => (i,false)

theorem negativeClause_iff (options m : Nat) (a : Nat → Bool) :
    (negativeClause options m).eval a = true ↔
      ∃ i < options, m.testBit i = true ∧ a i = false := by
  simp [negativeClause,CNF.Clause.eval,List.any_eq_true]

/-- On a projected selector assignment the blocking clause is false
exactly when all options in the recorded positive witness were selected. -/
theorem negativeClause_eval {p : Problem} {b : Nat} (hb : b ∈ rawMasks p) (m : Nat) :
    (negativeClause p.options.size b).eval m.testBit = !below b m := by
  apply Bool.eq_iff_iff.mpr
  rw [negativeClause_iff]
  constructor
  · rintro ⟨i,_,hi,off⟩
    cases inc : below b m
    · rfl
    · have bit := (below_iff _ _).mp inc i hi
      simp_all
  · intro no
    apply Classical.byContradiction
    intro none
    have inc : below b m = true := (below_iff _ _).mpr (fun i hi => by
      cases hm : m.testBit i with
      | true => rfl
      | false => exact False.elim (none ⟨i,bit_bounded hb hi,hi,hm⟩))
    simp [inc] at no

/-- It suffices that every true marking satisfies the unclipped portion
of the option CNF. It may admit spurious assignments or contain only a
checked subset of all known input clauses. -/
theorem perm_of_blocked_option_cnf {p : Problem} (good : Good p) (listed : List Nat)
    (distinct : listed.Nodup) (positive : ∀ m ∈ listed, m ∈ rawMasks p)
    (base : CNF Nat) (sound : ∀ m ∈ rawMasks p, base.eval m.testBit = true)
    (unsat : (base ++ listed.map (negativeClause p.options.size)).Unsat) :
    (rawMasks p).Perm listed := by
  apply permutation_of_cover good listed distinct positive
  intro m hm
  apply Classical.byContradiction
  intro none
  have blocks : CNF.eval m.testBit (listed.map (negativeClause p.options.size)) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    rw [negativeClause_eval (positive b hb)]
    cases h : below b m with
    | false => rfl
    | true => exact False.elim (none ⟨b,hb,h⟩)
  have yes : (base ++ listed.map (negativeClause p.options.size) : CNF Nat).eval m.testBit = true :=
    by simp only [CNF.eval_append,sound m hm,blocks,Bool.and_self]
  exact Bool.noConfusion (yes.symm.trans (unsat _))

theorem length_of_blocked_option_cnf {p : Problem} (good : Good p) (listed : List Nat)
    (distinct : listed.Nodup) (positive : ∀ m ∈ listed, m ∈ rawMasks p)
    (base : CNF Nat) (sound : ∀ m ∈ rawMasks p, base.eval m.testBit = true)
    (unsat : (base ++ listed.map (negativeClause p.options.size)).Unsat) :
    (fullSolutions p).length = listed.length := by
  simpa [rawMasks] using (perm_of_blocked_option_cnf good listed distinct positive base sound unsat).length_eq

/-- Adapter for the existing polygon CNF with auxiliary variables. The
same raw counts follow from projected coverage, without uniqueness of an
extension to auxiliary variables. -/
theorem length_of_selector_cnf {p : Problem} (good : Good p)
    (cl : PositiveSearch.clean p = true) (co : SelectorCNF.coherent p = true)
    (bans : List (List Nat)) (distinct : (bans.map mask).Nodup)
    (positive : ∀ b ∈ bans, mask b ∈ rawMasks p)
    (naming : Nat → SelectorCNF.Var) (C : CNF Nat)
    (cert : SelectorCNF.Certified p bans naming C) (unsat : C.Unsat) :
    (fullSolutions p).length = bans.length := by
  rw [← List.length_map (f := mask) (as := bans)]
  apply length_of_cover good _ distinct
  · intro m hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact positive b hb
  · intro m hm
    obtain ⟨ids,hs,rfl⟩ := List.mem_map.mp hm
    obtain ⟨b,hb,sub⟩ := SelectorCNF.blocked_complete cl co cert unsat (List.mem_filter.mp hs).2
    refine ⟨mask b,List.mem_map.mpr ⟨b,hb,rfl⟩,(below_iff _ _).mpr ?_⟩
    intro i hi
    simp only [bit_mask,decide_eq_true_eq] at hi ⊢
    exact sub i hi

#print axioms permutation_of_cover
#print axioms length_of_blocked_option_cnf
#print axioms length_of_selector_cnf
end Census.TrivialMask
