import TrivialPositiveOrder

/-! When a candidate mask meets each original row in a certified singleton
and those singleton options occur in a genuine marking, the whole masks
agree. A record above the option bound is excluded explicitly. -/
namespace Census.ArchivePositive
open TrivialPositive TrivialMask

def Recorded (p : Problem) (masks : List Nat) : Prop :=
  ∀ m ∈ masks, m ∈ rawMasks p

theorem join {p : Problem} {a b : List Nat} (ha : Recorded p a) (hb : Recorded p b) :
    Recorded p (a++b) := fun m hm => (List.mem_append.mp hm).elim (ha m) (hb m)

/-- Ten-bit digits name one selected option at each row, in the original
row order. Every digit must be the full intersection with the archive mask. -/
def inspect (c : Columns) (m j : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | r::rs, packed =>
    let i := packed % 1024
    (m &&& r == 2^i) && chosen c j i && inspect c m j rs (packed >>> 10)

private theorem inspect_sound {c : Columns} {m j : Nat} (rs : List Nat) (v : Nat)
    (ok : inspect c m j rs v = true) :
    ∀ r ∈ rs, ∃ i, (m &&& r) = 2^i ∧ chosen c j i = true := by
  induction rs generalizing v with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨⟨eq,choice⟩,tail⟩ := (show (_ ∧ _) ∧ _ from by
      simpa only [inspect,Bool.and_eq_true,beq_iff_eq] using ok)
    intro word hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact ⟨_,eq,choice⟩
    · exact ih _ tail word mem

theorem matching {p : Problem} {c : Columns} {width : Nat} (good : Good p)
    (accepted : ∀ j < width, ∃ out ∈ fullSolutions p, (ids p c j).Perm out)
    {rows : List Nat} (words : rows = p.rows.map mask) {m j packed : Nat}
    (hj : j < width) (bound : m < 2^p.options.size) (ok : inspect c m j rows packed = true) :
    m ∈ rawMasks p := by
  obtain ⟨out,ho,perm⟩ := accepted j hj
  have row (r : List Nat) (hr : r ∈ p.rows) :=
    inspect_sound rows packed ok (mask r) (by rw [words]; exact List.mem_map_of_mem hr)
  have carry (i : Nat) (selected : chosen c j i = true) (hi : i < p.options.size) :
      i ∈ out := perm.mem_iff.mp (List.mem_filter.mpr ⟨List.mem_range.mpr hi,selected⟩)
  have hits (r : List Nat) (hr : r ∈ p.rows) : ∃ i ∈ r, m.testBit i = true := by
    obtain ⟨i,eq,_⟩ := row r hr
    have bit := congrArg (fun n : Nat => n.testBit i) eq
    simp only [Nat.testBit_and,bit_mask,Nat.testBit_two_pow_self,Bool.and_eq_true,
      decide_eq_true_eq] at bit
    exact ⟨i,bit.2,bit.1⟩
  have sub : below m (mask out) = true := (below_iff _ _).mpr fun i bit => by
    have hi : i < p.options.size := by
      apply Classical.byContradiction
      intro h
      have pow : 2^p.options.size ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound pow)] at bit
    obtain ⟨r,hr,ir⟩ := good.used i hi
    obtain ⟨k,eq,choice⟩ := row r hr
    have bi := congrArg (fun n : Nat => n.testBit i) eq
    have ik : k = i := by simpa [bit,bit_mask,ir,Nat.testBit_two_pow,eq_comm] using bi
    subst k
    simpa using carry i choice hi
  exact List.mem_map.mpr ⟨out,ho,exact_of_meets good hits ho sub⟩

def block (c : Columns) (width limit : Nat) (rows : List Nat) :
    List Nat → List (Nat × Nat) → Bool
  | [], [] => true
  | m::ms, (j,packed)::ds => decide (j < width) && decide (m < limit) &&
      inspect c m j rows packed && block c width limit rows ms ds
  | _,_ => false

theorem block_sound {p : Problem} {c : Columns} {width : Nat} (good : Good p)
    (accepted : ∀ j < width, ∃ out ∈ fullSolutions p, (ids p c j).Perm out)
    {rows : List Nat} (words : rows = p.rows.map mask)
    (ms : List Nat) (ds : List (Nat × Nat)) {limit : Nat} (limit_eq : limit = 2^p.options.size)
    (check : block c width limit rows ms ds = true) : Recorded p ms := by
  induction ms generalizing ds with
  | nil => exact fun _ h => by simp at h
  | cons m ms ih =>
    cases ds with
    | nil => contradiction
    | cons pair ds =>
      obtain ⟨j,k⟩ := pair
      simp only [block,Bool.and_eq_true,decide_eq_true_eq] at check
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · exact matching good accepted words check.1.1.1 (limit_eq ▸ check.1.1.2) check.1.2
      · exact ih ds check.2 a hm

/-- A direct successful trace is a legal branch even if rows overlap. -/
private theorem trace_select (rows : List (List Nat)) (ids : List Nat) (m : Nat)
    {out : List Nat} (ok : trace m rows ids = some out) : out ∈ selections rows ids := by
  induction rows generalizing ids with
  | nil => simpa [trace,selections] using ok.symm
  | cons r rs ih =>
    rw [trace] at ok
    rw [selections]
    split at ok
    next hit => rw [if_pos hit]; exact ih ids ok
    next miss =>
      rw [if_neg miss]
      cases found : r.find? m.testBit with
      | none => simp [found] at ok
      | some i =>
        exact List.mem_flatMap.mpr ⟨i,List.mem_of_find?_eq_some found,
          ih _ (by simpa [found] using ok)⟩

theorem direct {p : Problem} {m : Nat} (h : leaf p m = 1) : m ∈ rawMasks p := by
  cases ht : trace m p.rows [] with
  | none => simp [leaf,ht] at h
  | some out =>
    have checks : mask out = m ∧ valid p out = true := by
      by_cases e : mask out = m <;> cases v : valid p out <;> simp_all [leaf]
    exact List.mem_map.mpr ⟨out,List.mem_filter.mpr ⟨trace_select _ _ _ ht,checks.2⟩,checks.1⟩

#print axioms block_sound
#print axioms direct
end Census.ArchivePositive
