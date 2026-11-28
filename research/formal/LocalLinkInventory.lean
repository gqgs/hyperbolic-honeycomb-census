import LocalLinkConjugacy
import Mathlib.Data.List.Nodup

namespace Census.LocalLinkTables
open Geometry.Recovery.RootLink

theorem listed_bound (c : Case) {m : Nat} (hm : m∈subsets c) : m < 2^(order c) := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
  have h := List.all_eq_true.mp (listedChecks c) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at h
  simpa using h.1.1.1.1

theorem mask_unique (c : Case) {m n : Nat} (hm : m∈subsets c) (hn : n∈subsets c)
    (eq : namedMembers c m=namedMembers c n) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases good : k<order c
  · let i : Fin (order c) := ⟨k,good⟩
    apply Bool.eq_iff_iff.mpr
    have h : symmetry c i∈namedMembers c m ↔ symmetry c i∈namedMembers c n := by rw [eq]
    simpa only [named_bit] using h
  · have b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt good)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (listed_bound c hm) b),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (listed_bound c hn) b)]

abbrev SubgroupsOf (c : Case) := {H : Subgroup (Equiv.Perm Flag) // H≤Aut (graph c)}

def indexedGroup (c : Case) (j : Fin (subsets c).length) : SubgroupsOf c :=
  ⟨namedSubgroup _ (List.get_mem (subsets c) j),named_le _ _⟩

noncomputable def allSubgroups (c : Fin 4) : Fin (subsets (early c)).length ≃ SubgroupsOf (early c) := by
  apply Equiv.ofBijective (indexedGroup (early c))
  constructor
  · intro i j e
    apply (distinctLists (early c)).get_inj_iff.mp
    apply mask_unique (early c) (List.get_mem _ _) (List.get_mem _ _)
    exact congrArg (fun h : SubgroupsOf (early c) => (h.val:Set (Equiv.Perm Flag))) e
  · rintro ⟨H,h⟩
    obtain ⟨m,hm,eq⟩ := subgroup_cases c H h
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨j,Subtype.ext (SetLike.coe_injective eq.symm)⟩

theorem subgroup_count (c : Fin 4) : Nat.card (SubgroupsOf (early c))=(subsets (early c)).length := by
  rw [←Nat.card_congr (allSubgroups c),Nat.card_fin]
theorem group_counts : Nat.card (Aut (graph 0))=6 ∧ Nat.card (Aut (graph 1))=4 ∧
    Nat.card (Aut (graph 2))=6 ∧ Nat.card (Aut (graph 3))=12 ∧
    Nat.card (Aut (graph 4))=48 ∧ Nat.card (Aut (graph 5))=24 := by
  simp only [automorphism_count]; decide
theorem subgroup_counts : Nat.card (SubgroupsOf (early 0))=6 ∧ Nat.card (SubgroupsOf (early 1))=5 ∧
    Nat.card (SubgroupsOf (early 2))=6 ∧ Nat.card (SubgroupsOf (early 3))=16 := by
  simp only [subgroup_count]; decide

theorem canonicalRepresentative (c : Fin 4) (j : Fin (subsets (early c)).length) :
    ∃ r : Fin (subsets (early c)).length, r.val = slot (repWord (early c)) j.val ∧
      r.val∈originalReps (early c) ∧
      IsConjugate (early c) ((subsets (early c))[j.val]!) ((subsets (early c))[r.val]!) := by
  let C := early c
  have tested := List.all_eq_true.mp (listedChecks C) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at tested
  let r : Fin (subsets C).length := ⟨slot (repWord C) j.val,tested.1.1.2⟩
  have cc : IsConjugate C ((subsets C)[j.val]!) ((subsets C)[r.val]!) := by
    apply (conjugate_iff _ _ _).mpr
    apply List.any_eq_true.mpr
    exact ⟨slot (conjWord C) j.val,List.mem_range.mpr tested.1.2,tested.2⟩
  refine ⟨r,rfl,List.mem_filter.mpr ⟨List.mem_range.mpr r.isLt,?_⟩,cc⟩
  exact beq_iff_eq.mpr ((conjugacy_classes c j r).mp cc)

theorem fullMask (c : Case) : namedMembers c (2^(order c)-1) = (Aut (graph c) : Set (Equiv.Perm Flag)) := by
  ext a
  constructor
  · rintro ⟨i,_,rfl⟩;exact symmetry_mem c i
  · intro h
    obtain ⟨i,rfl,_⟩ := (automorphism_list c a).mp h
    exact ⟨i,(Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true_eq.mpr i.isLt),rfl⟩

theorem unsplitLists : subsets 4=[2^(order 4)-1] ∧ subsets 5=[2^(order 5)-1] := by decide +kernel

#print axioms canonicalRepresentative

#print axioms subgroup_counts
#print axioms group_counts
end Census.LocalLinkTables
