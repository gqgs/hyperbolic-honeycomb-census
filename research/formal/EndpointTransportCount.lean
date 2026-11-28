import EndpointTransportWide
import TrivialMaskBounds
import Mathlib.Data.Finset.Card

namespace Census.EndpointTransport
open EndpointPartition TrivialMask

private theorem singleton_test (m i : Nat) : below (2^i) m = m.testBit i := by
  simpa [below] using below_add 0 m i

private def sheet (p : Problem) (i : Nat) : Finset Nat :=
  ((rawMasks p).filter (fun m => m.testBit i)).toFinset

private theorem mem_sheet {p : Problem} {i m : Nat} :
    m ∈ sheet p i ↔ m∈rawMasks p ∧ m.testBit i=true := by simp [sheet]

private theorem card_sheet (p : Problem) (good : Good p) (i : Nat) :
    (sheet p i).card=count p (2^i) := by
  rw [sheet,rawMasks,List.toFinset_card_of_nodup ((masks_nodup p good).filter _),←List.countP_eq_length_filter]
  simp [count,singleton_test,Function.comp_def]

theorem WideCompatible.image_mask {p q : Problem} {w : Nat} {c : Code} (h : WideCompatible p q c w)
    (cp : PositiveSearch.clean p=true) (cq : PositiveSearch.clean q=true) (lq : Layout q)
    (m : Nat) (actual : m ∈ rawMasks p) :
    ∃ n ∈ rawMasks q, ∀ j < p.options.size, n.testBit (c.optionAt w j)=m.testBit j := by
  obtain ⟨ids,real,rfl⟩ := List.mem_map.mp actual
  have valid := (List.mem_filter.mp real).2
  cases he : assembled p ids with
  | none => simp [Census.valid,he] at valid
  | some e =>
    obtain ⟨out,ho,perm,_,_,_⟩ := h.push_marks real he cp cq lq
    refine ⟨mask out,List.mem_map.mpr ⟨out,ho,rfl⟩,?_⟩
    intro j hj
    rw [bit_mask,bit_mask]
    apply decide_eq_decide.mpr
    constructor
    · intro mem
      obtain ⟨k,mk,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr mem)
      have v := (h.charts k ((of_assembly p ids e he).bounds _ mk)).leftInv
      rw [eq,(h.charts j hj).leftInv] at v
      exact v.symm ▸ mk
    · intro mem
      exact perm.mem_iff.mp (List.mem_map.mpr ⟨j,mem,rfl⟩)

/-- A verified relabeling induces an injection on raw original chart branches,
including their true multiplicities after row-order normalization. -/
theorem WideCompatible.count_le {p q : Problem} {w : Nat} {c : Code} (h : WideCompatible p q c w)
    (cp : PositiveSearch.clean p=true) (cq : PositiveSearch.clean q=true) (gp : Good p) (gq : Good q)
    (i : Nat) (hi : i < p.options.size) : count p (2^i) ≤ count q (2^c.optionAt w i) := by
  classical
  let f (m : Nat) : Nat := if e : m∈rawMasks p then (h.image_mask cp cq gq.toLayout m e).choose else 0
  have valid (m : Nat) (hm : m ∈ rawMasks p) :
      f m ∈ rawMasks q ∧ ∀ j < p.options.size, (f m).testBit (c.optionAt w j)=m.testBit j := by
    simpa only [f,dif_pos hm] using (h.image_mask cp cq gq.toLayout m hm).choose_spec
  rw [←card_sheet p gp,←card_sheet q gq]
  apply Finset.card_le_card_of_injOn f
  · intro m hm
    obtain ⟨real,bit⟩ := mem_sheet.mp hm
    exact mem_sheet.mpr ⟨(valid m real).1,((valid m real).2 i hi).trans bit⟩
  · intro m hm v hv eq
    have mt := (mem_sheet.mp hm).1
    have vt := (mem_sheet.mp hv).1
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases jh : j<p.options.size
    · rw [←(valid m mt).2 j jh,←(valid v vt).2 j jh,eq]
    · have no (x : Nat) (hx : x∈rawMasks p) : x.testBit j=false :=
        Bool.eq_false_iff.mpr (fun yes => jh (bit_bounded hx yes))
      rw [no m mt,no v vt]

#print axioms WideCompatible.count_le
end Census.EndpointTransport
