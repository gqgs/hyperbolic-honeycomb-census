import EndpointTransportWide
import trivial_search_rectangle

namespace Census.EndpointTransport
open EndpointPartition TrivialMask

/-- An image table may select charts in a different order. Pulling the normalized
list back recovers the original mask, so an entire seed branch is transported
with its original multiplicity. No bound on the seed itself is needed. -/
theorem WideCompatible.seed_count_le {p q : Problem} {w : Nat} {c : Code}
    (h : WideCompatible p q c w) (cp : PositiveSearch.clean p=true)
    (cq : PositiveSearch.clean q=true) (gp : Good p) (gq : Layout q) (seed : List Nat) :
    count p (mask seed) ≤ count q (mask (seed.map (c.optionAt w))) := by
  let keep (ys : List Nat) := below (mask (seed.map (c.optionAt w))) (mask ys)
  let pull (ys : List Nat) := mask (ys.map (optionSlot w c.inverseOptions))
  have cover : count p (mask seed) ≤ (((fullSolutions q).filter keep).map pull).length := by
    apply TrivialRectangle.cover_bound gp
    intro ids hs
    cases he : assembled p ids with
    | none =>
      have v := (List.mem_filter.mp hs.1).2
      simp [valid,he] at v
    | some e =>
      obtain ⟨out,ho,perm,_⟩ := h.push_marks hs.1 he cp cq gq
      have keepOut : keep out = true := by
        apply (below_iff _ _).mpr
        intro j hj
        have mem : j∈seed.map (c.optionAt w) := by simpa using hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
        have hit : i∈ids := by simpa using ((below_iff _ _).mp hs.2 i (by simpa using hi))
        simpa using (perm.mem_iff.mp (List.mem_map.mpr ⟨i,hit,rfl⟩))
      refine List.mem_map.mpr ⟨out,List.mem_filter.mpr ⟨ho,keepOut⟩,?_⟩
      have undone : (ids.map (c.optionAt w)).map (optionSlot w c.inverseOptions) = ids := by
        rw [List.map_map]
        exact (List.map_congr_left (g:=id) (fun i hi => (h.charts i ((of_assembly p ids e he).bounds _ hi)).leftInv)).trans (List.map_id ids)
      exact (mask_perm (perm.symm.map (optionSlot w c.inverseOptions))).trans (congrArg mask undone)
  simpa only [List.length_map,←List.countP_eq_length_filter] using cover

#print axioms WideCompatible.seed_count_le
end Census.EndpointTransport
