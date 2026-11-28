import EndpointTransportWide
import TrivialMaskBounds

namespace Census.EndpointTransport
open EndpointPartition TrivialMask

private def seedSheet (p : Problem) (ids : List Nat) : List Nat :=
  (rawMasks p).filter (below (mask ids))

private theorem mem_seedSheet {p : Problem} {ids : List Nat} {m : Nat} :
    m ∈ seedSheet p ids ↔ m ∈ rawMasks p ∧ ∀ j ∈ ids, m.testBit j = true := by
  simp [seedSheet, below_iff, bit_mask]

private theorem length_seedSheet (p : Problem) (ids : List Nat) :
    (seedSheet p ids).length = count p (mask ids) := by
  simp [seedSheet, rawMasks, count, ← List.countP_eq_length_filter, Function.comp_def]

private theorem injective_length (f : Nat → Nat) (xs ys : List Nat) (nd : xs.Nodup)
    (onto : ∀ x ∈ xs, f x ∈ ys)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hx := onto x (by simp)
    have lt := ih (ys.erase (f x)) tail (by
      intro t ht
      apply (List.mem_erase_of_ne ?_).mpr (onto t (by simp [ht]))
      intro eq
      exact fresh ((inj t (by simp [ht]) x (by simp) eq) ▸ ht))
      (fun t ht s hs e => inj t (by simp [ht]) s (by simp [hs]) e)
    rw [List.length_erase_of_mem hx] at lt
    have pos := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- Transport a marking, retaining the bits of every original chart. Only
the original row normalizer and the checked map on chart domains are used. -/
private theorem transportBits {p q : Problem} {w : Nat} {c : Code} (h : WideCompatible p q c w)
    (cp : PositiveSearch.clean p=true) (cq : PositiveSearch.clean q=true) (layout : Layout q)
    (m : Nat) (actual : m ∈ rawMasks p) :
    ∃ dest ∈ rawMasks q, ∀ i < p.options.size, dest.testBit (c.optionAt w i) = m.testBit i := by
  obtain ⟨ids, real, rfl⟩ := List.mem_map.mp actual
  have valid := (List.mem_filter.mp real).2
  cases he : assembled p ids with
  | none => simp [Census.valid, he] at valid
  | some e =>
    obtain ⟨out,ho,perm,_,_,_⟩ := h.push_marks real he cp cq layout
    refine ⟨mask out,List.mem_map.mpr ⟨out,ho,rfl⟩,?_⟩
    intro i hi
    simp only [bit_mask, decide_eq_decide]
    rw [←perm.mem_iff]
    constructor
    · intro mem
      obtain ⟨j,hj,equal⟩ := List.mem_map.mp mem
      have undo := (h.charts j ((of_assembly p ids e he).bounds j hj)).leftInv
      rw [equal,(h.charts i hi).leftInv] at undo
      exact undo.symm ▸ hj
    · exact fun mem => List.mem_map.mpr ⟨i,mem,rfl⟩

/-- Transport any finite conjunction of required chart choices. Distinct raw
markings remain distinct because the certificate transports every option bit. -/
theorem WideCompatible.count_seed_le {p q : Problem} {w : Nat} {c : Code}
    (h : WideCompatible p q c w) (cp : PositiveSearch.clean p = true)
    (cq : PositiveSearch.clean q = true) (gp : Good p) (gq : Good q)
    (ids : List Nat) (bounds : ∀ i ∈ ids, i < p.options.size) :
    count p (mask ids) ≤ count q (mask (ids.map (c.optionAt w))) := by
  classical
  let f (m : Nat) := if hm : m ∈ rawMasks p then (transportBits h cp cq gq.toLayout m hm).choose else 0
  have valid (m : Nat) (hm : m ∈ rawMasks p) :
      f m ∈ rawMasks q ∧ ∀ i < p.options.size, (f m).testBit (c.optionAt w i) = m.testBit i := by
    simpa only [f, dif_pos hm] using (transportBits h cp cq gq.toLayout m hm).choose_spec
  rw [← length_seedSheet p, ← length_seedSheet q]
  apply injective_length f _ _ ((masks_nodup p gp).filter _)
  · intro m hm
    obtain ⟨real, hits⟩ := mem_seedSheet.mp hm
    refine mem_seedSheet.mpr ⟨(valid m real).1, ?_⟩
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    exact ((valid m real).2 i (bounds i hi)).trans (hits i hi)
  · intro m hm n hn same
    have hm' := (mem_seedSheet.mp hm).1
    have hn' := (mem_seedSheet.mp hn).1
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < p.options.size
    · rw [← (valid m hm').2 i hi, ← (valid n hn').2 i hi, same]
    · have out (a : Nat) (ha : a ∈ rawMasks p) : a.testBit i = false :=
        Bool.eq_false_iff.mpr (fun yes => hi (bit_bounded ha yes))
      rw [out m hm', out n hn']

#print axioms WideCompatible.count_seed_le
end Census.EndpointTransport
