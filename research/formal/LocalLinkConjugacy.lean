import LocalLinkSubgroups
import LocalLinkConjLaws

namespace Census.LocalLinkTables
open Geometry.Recovery.RootLink

def conjugateId (c : Case) (g i : Fin (order c)) := mulId c (mulId c g i) (invId c g)
theorem symmetry_conj (c : Case) (g i : Fin (order c)) :
    symmetry c (conjugateId c g i) = symmetry c g * symmetry c i * (symmetry c g)⁻¹ := by
  simp only [conjugateId,symmetry_mul,symmetry_inv]

def IsConjugate (c : Case) (m n : Nat) : Prop := ∃ g∈Aut (graph c),
  ∀ a : Equiv.Perm Flag, a∈namedMembers c m ↔ g*a*g⁻¹∈namedMembers c n

private theorem probe_iff (c : Case) (m n : Nat) (g : Fin (order c)) :
    conjugacyTest c m n g.val=true ↔ ∀ i : Fin (order c),
      m.testBit i.val=n.testBit (conjugateId c g i).val := by
  constructor
  · intro ok i;exact beq_iff_eq.mp (List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt))
  · intro all
    exact List.all_eq_true.mpr (fun i hi => beq_iff_eq.mpr (all ⟨i,List.mem_range.mp hi⟩))

private theorem mem_typed {c m a} (h : a∈namedMembers c m) : a∈Aut (graph c) := by
  obtain ⟨i,_,rfl⟩ := h
  exact symmetry_mem _ _

theorem conjugate_iff (c : Case) (m n : Nat) : IsConjugate c m n ↔ conjugateSome c m n=true := by
  constructor
  · rintro ⟨g,hg,conj⟩
    obtain ⟨k,rfl,_⟩ := (automorphism_list c g).mp hg
    apply List.any_eq_true.mpr
    refine ⟨k.val,List.mem_range.mpr k.isLt,(probe_iff c m n k).mpr ?_⟩
    intro i
    apply Bool.eq_iff_iff.mpr
    simpa only [←symmetry_conj,named_bit] using conj (symmetry c i)
  · intro ok
    obtain ⟨g,mem,p⟩ := List.any_eq_true.mp ok
    let k : Fin (order c) := ⟨g,List.mem_range.mp mem⟩
    have eq := (probe_iff c m n k).mp p
    refine ⟨symmetry c k,symmetry_mem c k,?_⟩
    intro a
    by_cases ha : a ∈ Aut (graph c)
    · obtain ⟨i,rfl,_⟩ := (automorphism_list c a).mp ha
      simpa only [←symmetry_conj,named_bit] using (Bool.eq_iff_iff.mp (eq i))
    · constructor
      · exact fun h => (ha (mem_typed h)).elim
      · intro h
        have typed := mem_typed h
        let G := Aut (graph c)
        have hk : symmetry c k ∈ G := symmetry_mem _ _
        have r := G.mul_mem (G.mul_mem (G.inv_mem hk) typed) hk
        have aeq : (symmetry c k)⁻¹*(symmetry c k*a*(symmetry c k)⁻¹)*(symmetry c k)=a := by group
        exact (ha (aeq ▸ r)).elim

theorem conjugacy_classes (c : Fin 4) (j k : Fin (subsets (early c)).length) :
    IsConjugate (early c) ((subsets (early c))[j.val]!) ((subsets (early c))[k.val]!) ↔
      slot (repWord (early c)) j.val=slot (repWord (early c)) k.val := by
  rw [conjugate_iff]
  have eq := beq_iff_eq.mp (classes c j k)
  exact ⟨fun h => beq_iff_eq.mp (eq.trans h),fun h => eq.symm.trans (beq_iff_eq.mpr h)⟩

#print axioms conjugacy_classes
end Census.LocalLinkTables
