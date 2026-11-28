import PositiveSearch

/-! A successful packed side assembly is exactly a partition of the flag
indices. This characterization permits arbitrary reordering of chart
options and rows when transferring a completed endpoint system. -/
namespace Census.EndpointPartition

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def active (p : Problem) (x i : Nat) : Bool := (p.options[i]?.getD default).domain.testBit x

structure Partition (p : Problem) (ids : List Nat) : Prop where
  bounds : ∀ i ∈ ids, i < p.options.size
  count : ∀ x, ids.countP (active p x) = (decide (x < p.n)).toNat

private theorem fold_none (p : Problem) (l : List Nat) : l.foldl (place p) none = none := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

private theorem bit_add (d a x : Nat) (dis : d &&& a = 0) :
    ((d ||| a).testBit x).toNat = (d.testBit x).toNat + (a.testBit x).toNat := by
  have h : (d.testBit x && a.testBit x) = false := by
    simpa using congrArg (fun t : Nat => t.testBit x) dis
  cases hd : d.testBit x <;> cases ha : a.testBit x <;> simp [hd,ha] at h ⊢

private theorem fold_count (p : Problem) (l : List Nat) (d v D V : Nat)
    (h : l.foldl (place p) (some (d,v)) = some (D,V)) :
    (∀ i ∈ l, i < p.options.size) ∧
    ∀ x, (D.testBit x).toNat = (d.testBit x).toNat + l.countP (active p x) := by
  induction l generalizing d v with
  | nil =>
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons i l ih =>
    cases ha : p.options[i]? with
    | none => simp [place,ha,fold_none] at h
    | some a =>
      by_cases hd : d &&& a.domain = 0
      · have rest : l.foldl (place p) (some (d ||| a.domain,v ||| a.value)) = some (D,V) := by
          simpa [place,ha,hd] using h
        obtain ⟨bounds,bits⟩ := ih _ _ rest
        refine ⟨?_,?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | ht
          · exact (Array.getElem?_eq_some_iff.mp ha).1
          · exact bounds _ ht
        · intro x
          rw [bits,bit_add _ _ _ hd,List.countP_cons]
          simp only [active,ha,Option.getD_some]
          cases a.domain.testBit x <;> simp <;> omega
      · simp [place,ha,hd,fold_none] at h

theorem of_assembly (p : Problem) (ids : List Nat) (e : Nat) (h : assembled p ids = some e) :
    Partition p ids := by
  cases hz : ids.foldl (place p) (some (0,0)) with
  | none => simp [assembled,hz] at h
  | some z =>
    obtain ⟨d,v⟩ := z
    by_cases hd : d = 2^p.n-1
    · obtain ⟨hb,hh⟩ := fold_count p ids _ _ _ _ hz
      exact ⟨hb,fun x => by simpa [hd,Nat.testBit_two_pow_sub_one] using (hh x).symm⟩
    · simp [assembled,hz,hd] at h

private theorem make_fold (p : Problem) (l : List Nat) (d v D : Nat)
    (bound : ∀ i ∈ l, i < p.options.size)
    (parts : ∀ x, (d.testBit x).toNat + l.countP (active p x) = (D.testBit x).toNat) :
    ∃ V, l.foldl (place p) (some (d,v)) = some (D,V) := by
  induction l generalizing d v with
  | nil =>
    have eq : d = D := Nat.eq_of_testBit_eq fun x => by
      have h := parts x
      cases ha : d.testBit x <;> cases hb : D.testBit x <;> simp_all
    subst D
    exact ⟨v,rfl⟩
  | cons i l ih =>
    have hi := bound i (by simp)
    let a := p.options[i]
    have ha : p.options[i]? = some a := Array.getElem?_eq_getElem hi
    have hparts (x : Nat) := parts x
    simp only [List.countP_cons,active,ha,Option.getD_some] at hparts
    have hd : d &&& a.domain = 0 := by
      apply Nat.eq_of_testBit_eq
      intro x
      have h := hparts x
      cases h₁ : d.testBit x <;> cases h₂ : a.domain.testBit x <;> cases h₃ : D.testBit x <;>
        simp_all
    have newParts (x : Nat) :
        ((d ||| a.domain).testBit x).toNat + l.countP (active p x) = (D.testBit x).toNat := by
      rw [bit_add _ _ _ hd]
      have h := hparts x
      cases ha' : a.domain.testBit x <;> simp [ha'] at h ⊢ <;> omega
    obtain ⟨V,hV⟩ := ih (d ||| a.domain) (v ||| a.value)
      (fun j hj => bound j (List.mem_cons_of_mem _ hj)) newParts
    exact ⟨V,by simpa [place,ha,hd] using hV⟩

theorem assembly_of (p : Problem) (ids : List Nat) (h : Partition p ids) :
    ∃ e, assembled p ids = some e := by
  obtain ⟨v,hv⟩ := make_fold p ids 0 0 (2^p.n-1) h.bounds
    (fun x => by simpa [Nat.testBit_two_pow_sub_one] using h.count x)
  exact ⟨v,by simp [assembled,hv]⟩

structure Layout (p : Problem) : Prop where
  row : ∀ r ∈ p.rows, ∃ x < p.n, ∀ i < p.options.size, i ∈ r ↔ active p x i = true
  used : ∀ i < p.options.size, ∃ r ∈ p.rows, i ∈ r

theorem selection_nodup (rs : List (List Nat)) (ids out : List Nat) (hc : ids.Nodup)
    (member : out ∈ selections rs ids) : out.Nodup := by
  induction rs generalizing ids with
  | nil =>
    have e : out = ids := by simpa [selections] using member
    simpa [e] using hc
  | cons r rs ih =>
    rw [selections] at member
    split at member
    · exact ih ids hc member
    · rename_i h
      obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp member
      have fresh : i ∉ ids := fun q => h (List.any_eq_true.mpr ⟨_,hi,by simpa using q⟩)
      exact ih _ (List.nodup_cons.mpr ⟨fresh,hc⟩) hm

theorem Partition.perm {p : Problem} {a b : List Nat} (h : Partition p a) (eq : a.Perm b) :
    Partition p b := ⟨fun i hi => h.bounds i (eq.mem_iff.mpr hi),fun x =>
      (eq.countP_eq (active p x)).symm.trans (h.count x)⟩

/-- A disjoint full cover can be selected in the table's own row order.
The output is a permutation of the original indices. -/
theorem normalize {p : Problem} (layout : Layout p) (ids : List Nat) (part : Partition p ids)
    (nd : ids.Nodup) : ∃ out ∈ selections p.rows [], ids.Perm out := by
  have witness (r : List Nat) (hr : r ∈ p.rows) :
      ∃ i ∈ r, i ∈ ids ∧ ∀ j ∈ r, j ∈ ids → j = i := by
    obtain ⟨x,hx,covers⟩ := layout.row _ hr
    have one : (ids.filter (active p x)).length = 1 := by
      rw [← List.countP_eq_length_filter,part.count]
      simp [hx]
    obtain ⟨i,only⟩ := List.length_eq_one_iff.mp one
    have hmem : i ∈ ids.filter (active p x) := by simp [only]
    obtain ⟨hi,bit⟩ := List.mem_filter.mp hmem
    refine ⟨i,(covers i (part.bounds _ hi)).mpr bit,hi,?_⟩
    intro j hj hj'
    have hmem' := List.mem_filter.mpr ⟨hj', (covers j (part.bounds _ hj')).mp hj⟩
    simpa [only] using hmem'
  obtain ⟨out,hm,eq⟩ := selectionExhaustive p.rows ids
    (fun r hr => by obtain ⟨i,a,b,_⟩ := witness r hr; exact ⟨i,a,b⟩)
    (fun r hr i hi ti j hj tj => by
      obtain ⟨k,_,_,unique⟩ := witness r hr
      exact (unique i hi ti).trans (unique j hj tj).symm)
    (fun i hi => layout.used i (part.bounds _ hi))
  refine ⟨out,hm,List.perm_iff_count.mpr fun i => ?_⟩
  rw [nd.count,(selection_nodup _ [] _ (by simp) hm).count]
  by_cases hi : i ∈ ids <;> simp [eq i,hi]

#print axioms assembly_of
#print axioms normalize
end Census.EndpointPartition
