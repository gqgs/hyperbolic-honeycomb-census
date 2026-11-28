import EndpointTransportCount

namespace Census.EndpointTransport
open EndpointPartition TrivialMask

private def region (p : Problem) (r : Nat) : Finset Nat :=
  ((rawMasks p).filter (below r)).toFinset

private theorem mem_region {p : Problem} {r m : Nat} :
    m∈region p r ↔ m∈rawMasks p ∧ below r m=true := by simp [region]

private theorem card_region (p : Problem) (good : Good p) (r : Nat) :
    (region p r).card=count p r := by
  rw [region,rawMasks,List.toFinset_card_of_nodup ((masks_nodup p good).filter _),←List.countP_eq_length_filter]
  simp [count,Function.comp_def]

private theorem seedBits (ids : List Nat) (m : Nat) :
    below (mask ids) m=true ↔ ∀ i ∈ ids, m.testBit i=true := by
  rw [below_iff]
  simp only [bit_mask,decide_eq_true_eq]

/-- Transport an arbitrary finite list of required original charts and retain
the raw ordered-selector multiplicities. -/
theorem WideCompatible.seed_count_le {p q : Problem} {w : Nat} {c : Code} (h : WideCompatible p q c w)
    (cp : PositiveSearch.clean p=true) (cq : PositiveSearch.clean q=true) (gp : Good p) (gq : Good q)
    (seed : List Nat) (bound : ∀ i ∈ seed, i<p.options.size) :
    count p (mask seed) ≤ count q (mask (seed.map (c.optionAt w))) := by
  classical
  let f (m : Nat) : Nat := if e : m∈rawMasks p then (h.image_mask cp cq gq.toLayout m e).choose else 0
  have valid (m : Nat) (hm : m ∈ rawMasks p) :
      f m ∈ rawMasks q ∧ ∀ k < p.options.size, (f m).testBit (c.optionAt w k)=m.testBit k := by
    simpa only [f,dif_pos hm] using (h.image_mask cp cq gq.toLayout m hm).choose_spec
  rw [←card_region p gp,←card_region q gq]
  apply Finset.card_le_card_of_injOn f
  · intro m hm
    obtain ⟨real,bit⟩ := mem_region.mp hm
    refine mem_region.mpr ⟨(valid m real).1,(seedBits _ _).mpr ?_⟩
    intro u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    exact ((valid m real).2 j (bound j hj)).trans ((seedBits _ _).mp bit j hj)
  · intro m hm v hv eq
    have mt := (mem_region.mp hm).1
    have vt := (mem_region.mp hv).1
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases kh : k<p.options.size
    · rw [←(valid m mt).2 k kh,←(valid v vt).2 k kh,eq]
    · have no (x : Nat) (hx : x∈rawMasks p) : x.testBit k=false :=
        Bool.eq_false_iff.mpr (fun yes => kh (bit_bounded hx yes))
      rw [no m mt,no v vt]

theorem WideCompatible.pair_count_le {p q : Problem} {w : Nat} {c : Code} (h : WideCompatible p q c w)
    (cp : PositiveSearch.clean p=true) (cq : PositiveSearch.clean q=true) (gp : Good p) (gq : Good q)
    (i j : Nat) (hi : i<p.options.size) (hj : j<p.options.size) :
    count p (2^i ||| 2^j) ≤ count q (2^c.optionAt w i ||| 2^c.optionAt w j) := by
  have bounded (x : Nat) (hx : x∈[i,j]) : x<p.options.size := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj
  simpa only [mask,PositiveSearch.optionMask,List.map_cons,List.map_nil,Nat.or_zero] using
    h.seed_count_le cp cq gp gq [i,j] bounded

#print axioms WideCompatible.seed_count_le
end Census.EndpointTransport
