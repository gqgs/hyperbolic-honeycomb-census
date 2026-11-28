import TrivialMaskLeaf

namespace Census.TrivialMask
open EndpointPartition

private theorem or_eq_zero (a b : Nat) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have bits (i : Nat) : a.testBit i = false ∧ b.testBit i = false := by
      have eq := congrArg (fun n : Nat => n.testBit i) h
      simpa using eq
    exact ⟨Nat.eq_of_testBit_eq (fun i => by simpa using (bits i).1),
      Nat.eq_of_testBit_eq (fun i => by simpa using (bits i).2)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem place_comm (p : Problem) (z : Option (Nat × Nat)) (i j : Nat) :
    place p (place p z i) j = place p (place p z j) i := by
  cases z with
  | none => rfl
  | some de =>
    obtain ⟨d,e⟩ := de
    cases ha : p.options[i]? with
    | none =>
      cases hb : p.options[j]? with
      | none => simp [place,ha,hb]
      | some b => by_cases b' : d &&& b.domain = 0 <;> simp [place,ha,hb,b']
    | some a =>
      cases hb : p.options[j]? with
      | none => by_cases a' : d &&& a.domain = 0 <;> simp [place,ha,hb,a']
      | some b =>
        by_cases a' : d &&& a.domain = 0 <;>
          by_cases b' : d &&& b.domain = 0 <;>
            by_cases ab : a.domain &&& b.domain = 0 <;>
              simp [place,ha,hb,a',b',Nat.and_distrib_right,or_eq_zero,
                Nat.and_comm b.domain a.domain,ab,Nat.or_assoc,Nat.or_comm a.domain b.domain,
                Nat.or_comm a.value b.value]

/-- Packed endpoint assembly and therefore every validity test is
independent of the order of the selected option IDs. -/
theorem assembled_perm {p : Problem} {ids out : List Nat} (perm : ids.Perm out) :
    assembled p ids = assembled p out := by
  unfold assembled
  rw [perm.foldl_eq' (fun i _ j _ z => place_comm p z i j)]

theorem mask_perm {ids out : List Nat} (perm : ids.Perm out) : mask ids = mask out := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [bit_mask]
  simp only [perm.mem_iff]

theorem mem_masks_of_valid {p : Problem} (layout : Layout p) {ids : List Nat}
    (distinct : ids.Nodup) (accept : valid p ids = true) :
    mask ids ∈ (fullSolutions p).map mask := by
  cases ha : assembled p ids with
  | none => simp [valid,ha] at accept
  | some e =>
    obtain ⟨out,hout,perm⟩ := normalize layout ids (of_assembly p ids e ha) distinct
    have same := assembled_perm (p := p) perm
    have pass : valid p out = true := by simpa only [valid,← same] using accept
    exact List.mem_map.mpr ⟨out,List.mem_filter.mpr ⟨hout,pass⟩,(mask_perm perm).symm⟩

/-- Proof-facing dictionary between unordered selected options and the
original selector. Any duplicate-free ordering may certify its endpoint. -/
theorem mem_masks_iff_valid (p : Problem) (layout : Layout p) (m : Nat) :
    m ∈ (fullSolutions p).map mask ↔ ∃ ids, ids.Nodup ∧ mask ids = m ∧ valid p ids = true := by
  constructor
  · intro h
    obtain ⟨ids,hin,eq⟩ := List.mem_map.mp h
    obtain ⟨hs,hv⟩ := List.mem_filter.mp hin
    exact ⟨ids,selection_nodup p.rows [] _ (by simp) hs,eq,hv⟩
  · rintro ⟨ids,nd,rfl,hv⟩
    exact mem_masks_of_valid layout nd hv

def acceptOrder (p : Problem) (m : Nat) (ids : List Nat) : Bool :=
  mask ids == m && decide ids.Nodup && valid p ids

/-- A positive leaf requires just one validity test in the adaptive
branch's own order. No reconstruction in the original row order is needed. -/
theorem count_one_of_accept {p : Problem} (good : Good p) {m : Nat} {ids : List Nat}
    (h : acceptOrder p m ids = true) : count p m = 1 := by
  simp only [acceptOrder,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,nd⟩,hv⟩ := h
  obtain ⟨row,one⟩ := (mem_masks_iff p good _).mp (mem_masks_of_valid good.toLayout nd hv)
  exact (terminal p good _ row).trans one

#print axioms count_one_of_accept
#print axioms mem_masks_iff_valid
end Census.TrivialMask
