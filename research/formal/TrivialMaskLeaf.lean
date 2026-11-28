import TrivialMask

namespace Census.TrivialMask
open EndpointPartition

def rowOK (p : Problem) (m : Nat) : Bool :=
  p.rows.all fun r => r.countP m.testBit == 1

/-- Follow one option in each unhit row. The membership check at the
leaf also rejects masks carrying indices outside the actual option table. -/
def trace (m : Nat) : List (List Nat) → List Nat → Option (List Nat)
  | [], ids => some ids
  | r::rs, ids =>
    if r.any (fun i => ids.contains i) then trace m rs ids
    else (r.find? m.testBit).bind (fun i => trace m rs (i::ids))

def leaf (p : Problem) (m : Nat) : Nat :=
  ((trace m p.rows []).any (fun ids => mask ids == m && valid p ids)).toNat

theorem exact_of_meets {p : Problem} (good : Good p) {m : Nat}
    (hits : ∀ r ∈ p.rows, ∃ i ∈ r, m.testBit i = true)
    {ids : List Nat} (inSol : ids ∈ fullSolutions p)
    (inc : below m (mask ids) = true) : mask ids = m := by
  have sub := (below_iff _ _).mp inc
  have bounds : ∀ i ∈ ids, i < p.options.size := by
    obtain ⟨_,v⟩ := List.mem_filter.mp inSol
    cases ha : assembled p ids with
    | none => simp [valid,ha] at v
    | some e => exact (of_assembly p ids e ha).bounds
  apply Nat.eq_of_testBit_eq
  intro i
  cases hm : m.testBit i
  · cases hb : (mask ids).testBit i
    · rfl
    · have hi : i ∈ ids := by simpa using hb
      obtain ⟨r,hr,hir⟩ := good.used _ (bounds _ hi)
      obtain ⟨j,hjr,bj⟩ := hits r hr
      obtain ⟨a,one⟩ := one_hit good inSol hr
      have ia : i = a := by simpa [one] using List.mem_filter.mpr ⟨hir,hb⟩
      have ja : j = a := by simpa [one] using List.mem_filter.mpr ⟨hjr,sub _ bj⟩
      have ij := ia.trans ja.symm
      simp_all
  · exact sub i hm

private theorem flat_keep {α β} (r : List α) (g : α → List β) (f : α → Bool)
    (vanish : ∀ i ∈ r, f i = false → g i = []) :
    r.flatMap g = (r.filter f).flatMap g := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    have rest := ih (fun j hj => vanish j (by simp [hj]))
    cases h : f i <;> simp [h,rest,vanish]

private def goodFor (p : Problem) (m : Nat) (ids : List Nat) : Bool :=
  mask ids == m && valid p ids

private theorem trace_eq (p : Problem) (m : Nat) (rs : List (List Nat))
    (one : ∀ r ∈ rs, r.countP m.testBit = 1) (ids : List Nat) :
    (selections rs ids).filter (goodFor p m) =
      ((trace m rs ids).toList.filter (goodFor p m)) := by
  induction rs generalizing ids with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun s hs => one s (by simp [hs]))
    obtain ⟨a,only⟩ := List.length_eq_one_iff.mp
      (show (r.filter m.testBit).length = 1 by rw [← List.countP_eq_length_filter,one r (by simp)])
    by_cases hit : r.any (fun i => ids.contains i) = true
    · simpa only [selections,trace,if_pos hit] using tail ids
    · simp only [selections,trace,if_neg hit,List.filter_flatMap]
      have prune (i : Nat) (_ : i ∈ r) (off : m.testBit i = false) :
          (selections rs (i::ids)).filter (goodFor p m) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro out hout hg
        have eq' : mask out = m := by
          simp only [goodFor,Bool.and_eq_true,beq_iff_eq] at hg
          exact hg.1
        have hi := PositiveSearch.contains_prefix hout i (by simp)
        have bit : (mask out).testBit i = true := by simpa using hi
        rw [eq',off] at bit
        contradiction
      rw [flat_keep r _ m.testBit prune,only]
      have hf : r.find? m.testBit = some a := by
        rw [← List.head?_filter,only]
        rfl
      simp [hf,tail]

theorem terminal (p : Problem) (good : Good p) (m : Nat) (ok : rowOK p m = true) :
    count p m = leaf p m := by
  have one (r : List Nat) (hr : r ∈ p.rows) : r.countP m.testBit = 1 :=
    beq_iff_eq.mp (List.all_eq_true.mp ok r hr)
  have hits (r : List Nat) (hr : r ∈ p.rows) : ∃ i ∈ r, m.testBit i = true := by
    obtain ⟨i,only⟩ := List.length_eq_one_iff.mp
      (show (r.filter m.testBit).length = 1 by rw [← List.countP_eq_length_filter,one r hr])
    exact ⟨i,List.mem_filter.mp (show i ∈ r.filter m.testBit by simp [only])⟩
  have eq : ((fullSolutions p).filter fun ids => below m (mask ids)) =
      (selections p.rows []).filter (goodFor p m) := by
    unfold fullSolutions
    rw [List.filter_filter]
    apply List.filter_congr
    intro ids hm
    cases hv : valid p ids
    · simp [hv,goodFor]
    · have hs := List.mem_filter.mpr ⟨hm,hv⟩
      apply Bool.eq_iff_iff.mpr
      simp only [hv,goodFor,Bool.and_true,beq_iff_eq]
      exact ⟨exact_of_meets good hits hs,fun e => by simp [e,below]⟩
  rw [count,List.countP_eq_length_filter,eq,trace_eq p m _ one]
  unfold leaf
  cases trace m p.rows [] with
  | none => rfl
  | some a =>
    change (([a].filter (goodFor p m)).length) = (goodFor p m a).toNat
    cases h : goodFor p m a <;> simp [h]

theorem rowOK_of_solution {p : Problem} (good : Good p) {ids : List Nat}
    (inSol : ids ∈ fullSolutions p) : rowOK p (mask ids) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨_,one⟩ := one_hit good inSol hr
  simp [List.countP_eq_length_filter,one]

/-- Every mask has at most one preimage, counting repeated selector
occurrences. This establishes injectivity on original marked selections. -/
theorem masks_nodup (p : Problem) (good : Good p) :
    ((fullSolutions p).map mask).Nodup := by
  apply List.nodup_iff_count.mpr
  intro m
  by_cases mem : m ∈ (fullSolutions p).map mask
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    have ok := rowOK_of_solution good ha
    have one (r : List Nat) (hr : r ∈ p.rows) : r.countP (mask a).testBit = 1 :=
      beq_iff_eq.mp (List.all_eq_true.mp ok r hr)
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    have orig : ((fullSolutions p).filter ((· == mask a) ∘ mask)) =
        (selections p.rows []).filter (goodFor p (mask a)) := by
      unfold fullSolutions
      rw [List.filter_filter]
      rfl
    rw [orig,trace_eq p _ _ one]
    cases trace (mask a) p.rows [] with
    | none => simp
    | some b => cases h : goodFor p (mask a) b <;> simp [h]
  · simp [List.count_eq_zero_of_not_mem mem]

/-- A Boolean membership test for an arbitrary option mask, independent
of the order in which its selected bits were chosen. -/
theorem mem_masks_iff (p : Problem) (good : Good p) (m : Nat) :
    m ∈ (fullSolutions p).map mask ↔ rowOK p m = true ∧ leaf p m = 1 := by
  constructor
  · intro hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    have ok := rowOK_of_solution good ha
    refine ⟨ok,?_⟩
    have pos : 0 < count p (mask a) := List.countP_pos_iff.mpr ⟨a,ha,by simp [below]⟩
    rw [terminal p good _ ok] at pos
    have le : leaf p (mask a) ≤ 1 := Bool.toNat_le _
    omega
  · rintro ⟨ok,value⟩
    have pos : 0 < count p m := by rw [terminal p good _ ok,value]; decide
    obtain ⟨a,ha,bits⟩ := List.countP_pos_iff.mp pos
    have hits (r : List Nat) (hr : r ∈ p.rows) : ∃ i ∈ r, m.testBit i = true := by
      have e : r.countP m.testBit = 1 := beq_iff_eq.mp (List.all_eq_true.mp ok r hr)
      exact List.countP_pos_iff.mp (by omega : 0 < r.countP m.testBit)
    exact List.mem_map.mpr ⟨a,ha,exact_of_meets good hits ha bits⟩

#print axioms mem_masks_iff

#print axioms masks_nodup

#print axioms terminal
end Census.TrivialMask
