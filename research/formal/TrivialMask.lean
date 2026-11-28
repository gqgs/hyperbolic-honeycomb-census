import EndpointPartition
import PositiveCores

/-! Markings are counted with their multiplicity in the original ordered
selector. An adaptive split can choose any row: its unique hit divides
the valid markings into disjoint classes. -/
namespace Census.TrivialMask
open EndpointPartition

abbrev mask := PositiveSearch.optionMask

@[simp] theorem bit_mask (ids : List Nat) (i : Nat) :
    (mask ids).testBit i = decide (i ∈ ids) := by
  induction ids with
  | nil => simp [mask,PositiveSearch.optionMask]
  | cons j js ih =>
    change (2^j ||| mask js).testBit i = _
    simp [Nat.testBit_two_pow,ih,eq_comm]

def below (a b : Nat) : Bool := a &&& b == a

theorem below_iff (a b : Nat) :
    below a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  simp only [below,beq_iff_eq]
  constructor
  · intro eq i bit
    have atBit := congrArg (fun n : Nat => n.testBit i) eq
    simpa [bit] using atBit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : a.testBit i <;> simp [hi,h]

theorem below_add (a b i : Nat) :
    below (2^i ||| a) b = (below a b && b.testBit i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,below_iff]
  constructor
  · intro h
    exact ⟨fun j hj => h j (by simp [hj]),h i (by simp [Nat.testBit_two_pow_self])⟩
  · rintro ⟨h,hi⟩ j hj
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with rfl | hj
    · exact hi
    · exact h j hj

def count (p : Problem) (required : Nat) : Nat :=
  (fullSolutions p).countP fun ids => below required (mask ids)

theorem root (p : Problem) : count p 0 = (fullSolutions p).length := by
  simp [count,below]

/-- Rows may overlap but cannot repeat an option within a row. Each row
is anchored to a flag by the earlier packed partition certificate. -/
structure Good (p : Problem) : Prop extends Layout p where
  simple : ∀ r ∈ p.rows, r.Nodup

theorem one_hit {p : Problem} (good : Good p) {ids : List Nat}
    (solution : ids ∈ fullSolutions p) {r : List Nat} (hr : r ∈ p.rows) :
    ∃ a, r.filter (mask ids).testBit = [a] := by
  obtain ⟨_,v⟩ := List.mem_filter.mp solution
  cases ha : assembled p ids with
  | none => simp [valid,ha] at v
  | some e =>
    have part := of_assembly p ids e ha
    obtain ⟨x,hx,anchor⟩ := good.row r hr
    have one : (ids.filter (active p x)).length = 1 := by
      rw [← List.countP_eq_length_filter,part.count]
      simp [hx]
    obtain ⟨a,only⟩ := List.length_eq_one_iff.mp one
    have ae : a ∈ ids.filter (active p x) := by simp [only]
    obtain ⟨amid,abit⟩ := List.mem_filter.mp ae
    have uniq (j : Nat) : j ∈ r.filter (mask ids).testBit ↔ j = a := by
      simp only [List.mem_filter,bit_mask,decide_eq_true_eq]
      constructor
      · rintro ⟨hrj,hj⟩
        have present := List.mem_filter.mpr ⟨hj,(anchor j (part.bounds j hj)).mp hrj⟩
        simpa [only] using present
      · intro h
        subst j
        exact ⟨(anchor a (part.bounds _ amid)).mpr abit,amid⟩
    have nodup := (good.simple r hr).filter (mask ids).testBit
    exact ⟨a,by
      cases hh : r.filter (mask ids).testBit with
      | nil => have := (uniq a).mpr rfl; simp [hh] at this
      | cons b bs =>
        have hb : b = a := (uniq b).mp (by simp [hh])
        subst b
        have no : bs = [] := by
          cases bs with
          | nil => rfl
          | cons c cs =>
            have hc : c = a := (uniq c).mp (by simp [hh])
            have hn := (List.nodup_cons.mp (hh ▸ nodup)).1
            exact False.elim (hn (by simp [hc]))
        simp [no]⟩

private def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::r => f i + total f r

private theorem sum_slices (xs : List (List Nat)) (r : List Nat)
    (f : List Nat → Bool) :
    total (fun i => xs.countP (fun a => f a && (mask a).testBit i)) r =
      xs.foldr (fun a n => (if f a then r.countP (mask a).testBit else 0) + n) 0 := by
  induction xs with
  | nil =>
    simp only [List.countP_nil,List.foldr_nil]
    induction r with
    | nil => rfl
    | cons i r ih => simp [total,ih]
  | cons a xs ih =>
    simp only [List.foldr_cons,← ih]
    clear ih
    induction r with
    | nil => simp [total]
    | cons i r ih =>
      rw [total,total,ih,List.countP_cons,List.countP_cons]
      cases f a <;> cases (mask a).testBit i <;> simp <;> omega

/-- Exact adaptive disjoint sum; the branching row need not be the
first row (nor chosen uniformly across the proof tree). -/
theorem split_count (p : Problem) (good : Good p) (required : Nat)
    (r : List Nat) (hr : r ∈ p.rows) :
    count p required = (r.map (fun i => count p (2^i ||| required))).sum := by
  have expand (row : List Nat) :
      (row.map (fun i => count p (2^i ||| required))).sum =
      total (fun i => (fullSolutions p).countP fun a =>
        below required (mask a) && (mask a).testBit i) row := by
    induction row with
    | nil => rfl
    | cons i row ih =>
      rw [List.map_cons,List.sum_cons,total,ih]
      simp only [count,below_add]
  rw [expand,sum_slices]
  generalize he : fullSolutions p = xs
  have all (a : List Nat) (ha : a ∈ xs) : r.countP (mask a).testBit = 1 := by
    obtain ⟨_,hs⟩ := one_hit good (he ▸ ha : a ∈ fullSolutions p) hr
    rw [List.countP_eq_length_filter,hs]
    rfl
  unfold count
  rw [he]
  clear he
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.countP_cons,List.foldr_cons,all a (by simp),← ih (fun b hb => all b (by simp [hb]))]
    cases below required (mask a) <;> simp [Nat.add_comm]

#print axioms split_count
end Census.TrivialMask
