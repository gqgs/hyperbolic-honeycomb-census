import LocalLinkGroups
import LocalLinkSubLaws
import TrivialMask

namespace Census.LocalLinkTables
open Geometry.Recovery.RootLink
abbrev early (c : Fin 4) : Case := c.castLE (by decide)

noncomputable def carrierMask (c : Case) (H : Subgroup (Equiv.Perm Flag)) : Nat := by
  classical
  exact (TrivialMask.mask ((List.range (order c)).filter fun j =>
    if small : j<order c then decide (symmetry c ⟨j,small⟩ ∈ H) else false)) % 2^(order c)

theorem carrier_bound (c : Case) (H : Subgroup (Equiv.Perm Flag)) :
    carrierMask c H < 2^(order c) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem carrier_bit (c : Case) (H : Subgroup (Equiv.Perm Flag)) (i : Fin (order c)) :
    (carrierMask c H).testBit i.val=true ↔ symmetry c i∈H := by
  classical
  simp [carrierMask,i.isLt]

private theorem inside {c m i} : i∈activeIds c m ↔ i<order c ∧ m.testBit i=true := by simp [activeIds]

theorem carrier_closed (c : Case) (H : Subgroup (Equiv.Perm Flag)) : closedMask c (carrierMask c H)=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (carrier_bit c H (identityId c)).mpr
    rw [symmetry_one]; exact H.one_mem
  · apply List.all_eq_true.mpr
    intro raw h
    obtain ⟨small,on⟩ := inside.mp h
    let i : Fin (order c) := ⟨raw,small⟩
    have a : symmetry c i∈H := (carrier_bit c H i).mp on
    refine Bool.and_eq_true_iff.mpr ⟨(carrier_bit c H (invId c i)).mpr ?_, ?_⟩
    · rw [symmetry_inv];exact H.inv_mem a
    · apply List.all_eq_true.mpr
      intro other ht
      obtain ⟨s,k⟩ := inside.mp ht
      let j : Fin (order c) := ⟨other,s⟩
      apply (carrier_bit c H (mulId c i j)).mpr
      rw [symmetry_mul]
      exact H.mul_mem a ((carrier_bit c H j).mp k)

def namedMembers (c : Case) (m : Nat) : Set (Equiv.Perm Flag) :=
  {a | ∃ i : Fin (order c), m.testBit i.val=true ∧ symmetry c i=a}

theorem named_bit (c : Case) (m : Nat) (i : Fin (order c)) :
    symmetry c i∈namedMembers c m ↔ m.testBit i.val=true := by
  constructor
  · rintro ⟨j,on,eq⟩
    obtain rfl := symmetry_injective c eq
    exact on
  · exact fun h => ⟨i,h,rfl⟩

theorem carrier_exact {c : Case} (H : Subgroup (Equiv.Perm Flag)) (le : H≤Aut (graph c)) :
    (H : Set (Equiv.Perm Flag))=namedMembers c (carrierMask c H) := by
  ext a
  constructor
  · intro h
    obtain ⟨i,rfl,_⟩ := (automorphism_list c a).mp (le h)
    exact (named_bit _ _ i).mpr ((carrier_bit _ _ i).mpr h)
  · rintro ⟨i,on,rfl⟩
    exact (carrier_bit _ _ i).mp on

theorem subgroup_cases (c : Fin 4) (H : Subgroup (Equiv.Perm Flag)) (le : H≤Aut (graph (early c))) :
    ∃ m∈subsets (early c), (H : Set (Equiv.Perm Flag))=namedMembers (early c) m := by
  have ok := exhaustive c (carrierMask (early c) H) (carrier_bound _ _)
  refine ⟨carrierMask (early c) H,?_,carrier_exact H le⟩
  simpa [recognize,carrier_closed] using ok

theorem subgroup_masks (c : Fin 4) (H : Subgroup (Equiv.Perm Flag)) (_le : H≤Aut (graph (early c))) :
    ∃ m∈subsets (early c), ∀ i : Fin (order (early c)), m.testBit i.val=true ↔ symmetry (early c) i∈H := by
  have ok := exhaustive c (carrierMask (early c) H) (carrier_bound _ _)
  exact ⟨_, by simpa [recognize,carrier_closed] using ok,carrier_bit _ _⟩

theorem closed_of_mem (c : Case) {m : Nat} (hm : m∈subsets c) : closedMask c m=true := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
  have h := List.all_eq_true.mp (listedChecks c) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at h
  simpa using h.1.1.1.2

def namedSubgroup (c : Case) {m : Nat} (hm : m∈subsets c) : Subgroup (Equiv.Perm Flag) where
  carrier := namedMembers c m
  one_mem' := by
    have z := (Bool.and_eq_true_iff.mp (closed_of_mem c hm)).1
    exact ⟨identityId c,z,symmetry_one c⟩
  inv_mem' := by
    rintro a ⟨i,on,rfl⟩
    have rule := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (closed_of_mem c hm)).2 i.val (inside.mpr ⟨i.isLt,on⟩)
    exact ⟨invId c i,(Bool.and_eq_true_iff.mp rule).1,symmetry_inv c i⟩
  mul_mem' := by
    rintro a b ⟨i,on,rfl⟩ ⟨j,present,rfl⟩
    have rule := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (closed_of_mem c hm)).2 i.val (inside.mpr ⟨i.isLt,on⟩)
    have active := List.all_eq_true.mp (Bool.and_eq_true_iff.mp rule).2 j.val (inside.mpr ⟨j.isLt,present⟩)
    exact ⟨mulId c i j,active,symmetry_mul c i j⟩

theorem named_le (c : Case) {m : Nat} (hm : m∈subsets c) : namedSubgroup c hm ≤ Aut (graph c) := by
  rintro a ⟨i,_,rfl⟩
  exact symmetry_mem c i

#print axioms subgroup_cases
#print axioms named_le
end Census.LocalLinkTables
