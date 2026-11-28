import TrivialMaskReplay

/-! Precertified same-row conflicts. A candidate meeting any selected
partner is impossible, by uniqueness at the row's anchoring flag. -/
namespace Census.TrivialMask.RowConflicts

structure Entry where
  rows : List Nat
  partners : Nat
deriving Inhabited

def incidentRows (p : Problem) (h : List Nat) : List Nat :=
  h.flatMap (fun j => p.rows[j]?.getD [])

def checkedEntry (p : Problem) (i : Nat) (e : Entry) : Bool :=
  e.rows.all (fun j => p.rows[j]?.any fun r => r.contains i) &&
    (e.partners == mask ((incidentRows p e.rows).filter (fun j => j != i)))

def Compatible (p : Problem) (i partners : Nat) : Prop :=
  ∀ ids ∈ fullSolutions p, i ∈ ids → ∀ j, partners.testBit j = true → j ∉ ids

theorem entry_sound (p : Problem) (good : Good p) (i : Nat) (e : Entry)
    (ok : checkedEntry p i e = true) : Compatible p i e.partners := by
  intro ids hs hi j hj hj'
  obtain ⟨anchor,check⟩ := Bool.and_eq_true_iff.mp ok
  have eql := beq_iff_eq.mp check
  rw [eql,bit_mask,decide_eq_true_eq,List.mem_filter] at hj
  obtain ⟨k,hk,onRow⟩ := List.mem_flatMap.mp hj.1
  have ar := List.all_eq_true.mp anchor k hk
  cases hr : p.rows[k]? with
  | none => simp [hr] at ar
  | some r =>
    have ir : i ∈ r := by simpa [hr] using ar
    have jr : j ∈ r := by simpa [hr] using onRow
    obtain ⟨a,single⟩ := one_hit good hs (List.mem_of_getElem? hr)
    have hi' : i ∈ r.filter (mask ids).testBit := List.mem_filter.mpr ⟨ir,by simpa using hi⟩
    have hj'' : j ∈ r.filter (mask ids).testBit := List.mem_filter.mpr ⟨jr,by simpa using hj'⟩
    have ai : i = a := by simpa [single] using hi'
    have aj : j = a := by simpa [single] using hj''
    exact (bne_iff_ne.mp hj.2) (aj.trans ai.symm)

def verified (p : Problem) (data : Array Entry) (start n : Nat) : Bool :=
  (List.range' start n).all (fun i => (data[i]?).any (checkedEntry p i))

theorem combine {p : Problem} {book : Array Entry} {i a b : Nat}
    (x : verified p book i a = true) (y : verified p book (i+a) b = true) :
    verified p book i (a+b) = true := by
  unfold verified at *
  rw [← List.range'_append_1,List.all_append,x,y]
  rfl

def GoodBook (p : Problem) (d : Array Entry) : Prop :=
  ∀ i e, d[i]? = some e → Compatible p i e.partners

theorem book_sound (p : Problem) (good : Good p) (d : Array Entry)
    (ok : verified p d 0 d.size = true) : GoodBook p d := by
  intro i e get
  have small := (Array.getElem?_eq_some_iff.mp get).1
  have mem : i ∈ List.range' 0 d.size := List.mem_range'.mpr ⟨i,small,by simp⟩
  exact entry_sound p good i e (by simpa [get] using List.all_eq_true.mp ok i mem)

/-- Lookup uses one bit test and one bitwise intersection, independent of
the number of selected options and of their order. -/
def clashes (book : Array Entry) (m i : Nat) : Bool :=
  m.testBit i && (book[i]?).any (fun e => (m &&& e.partners) != 0)

theorem clash_impossible {p : Problem} {d : Array Entry} (book : GoodBook p d)
    {m i : Nat} (fail : clashes d m i = true) : Impossible p m := by
  intro ids sub
  obtain ⟨given,overlap⟩ := Bool.and_eq_true_iff.mp fail
  have bit (j) (h : m.testBit j = true) : j ∈ ids := by
    simpa using (below_iff _ _).mp sub.2 j h
  cases eq : d[i]? with
  | none => simp [eq] at overlap
  | some e =>
    have nonzero : m &&& e.partners ≠ 0 := by simpa [eq] using overlap
    apply nonzero
    apply Nat.eq_of_testBit_eq
    intro j
    cases hm : m.testBit j <;> cases he : e.partners.testBit j <;> simp [hm,he]
    exact (book i e eq ids sub.1 (bit i given) j he) (bit j hm)

#print axioms clash_impossible
end Census.TrivialMask.RowConflicts
