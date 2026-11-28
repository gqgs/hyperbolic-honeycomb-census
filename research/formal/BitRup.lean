import Std.Sat.CNF

/-! A resolution-unit-propagation checker with supplied unit literals.
Even bit 2v is the negative literal of zero-based variable v; odd bit
2v+1 is its positive literal. All clause IDs are zero-based. -/
namespace Census.BitRup

def code (l : Nat × Bool) := 2*l.1 + l.2.toNat
def singleton (k : Nat) : Nat := 1 <<< k
def encode (cl : List (Nat × Bool)) := cl.foldr (fun l m => singleton (code l) ||| m) 0

def Lit (a : Nat → Bool) (k : Nat) := a (k/2) = decide (k%2 = 1)
def Sat (a : Nat → Bool) (c : Nat) := ∃ k, c.testBit k = true ∧ Lit a k
def flip (k : Nat) := if k%2=0 then k+1 else k-1

private theorem oneBit (k i : Nat) : (singleton k).testBit i = decide (k=i) := by
  simpa [singleton,Nat.shiftLeft_eq] using (Nat.testBit_two_pow (n:=k) (m:=i))

private theorem lit_code (a : Nat → Bool) (l : Nat × Bool) : Lit a (code l) ↔ a l.1 = l.2 := by
  rcases l with ⟨n,b⟩
  cases b <;> simp [code,Lit,Nat.mul_add_div,Nat.add_mod]

theorem sat_encode (a : Nat → Bool) (c : Std.Sat.CNF.Clause Nat) :
    Sat a (encode c) ↔ c.eval a = true := by
  induction c with
  | nil => simp [Sat,encode,Std.Sat.CNF.Clause.eval]
  | cons l ls ih =>
    have h : Sat a (encode (l::ls)) ↔ Lit a (code l) ∨ Sat a (encode ls) := by
      change (∃ k, (singleton (code l) ||| encode ls).testBit k = true ∧ Lit a k) ↔ _
      simp only [Nat.testBit_or,oneBit,Bool.or_eq_true,decide_eq_true_eq,or_and_right,exists_or]
      simp [Sat]
    rw [h,lit_code,ih]
    simp [Std.Sat.CNF.Clause.eval]

private theorem toggle (a : Nat → Bool) (k : Nat) (h : Lit a k) : ¬ Lit a (flip k) := by
  have q : k%2<2 := Nat.mod_lt _ (by decide)
  by_cases even : k%2=0
  · have d : (k+1)/2=k/2 := by omega
    have odd : (k+1)%2=1 := by omega
    simp [Lit,flip,even,d,odd] at h ⊢
    simpa using h
  · have d : (k-1)/2=k/2 := by omega
    have zero : (k-1)%2=0 := by omega
    have odd : k%2=1 := by omega
    simp [Lit,flip,d,odd,zero] at h ⊢
    simpa using h

private theorem subBit {c d : Nat} (h : c &&& d = c) {k : Nat} (mem : c.testBit k=true) :
    d.testBit k = true := by
  have b := congrArg (fun m : Nat => m.testBit k) h
  simpa [Nat.testBit_and,mem] using b

/-- A packed hint contains its prior clause ID above its low `width` bits,
which specify the proposed surviving literal. The final ID closes the
branch by a conflict. The same prior clause may be used more than once. -/
structure Step where
  hints : List Nat
  conflict : Nat

def check (row : Nat → Nat) (width bound : Nat) (dead : Nat) : List Nat → Nat → Bool
  | [], final => decide (final < bound ∧ row final &&& dead = row final)
  | h::hs, final =>
    let j := h >>> width
    let u := h % (1 <<< width)
    decide (j < bound ∧ row j &&& (dead ||| singleton u) = row j) &&
      check row width bound (dead ||| singleton (flip u)) hs final

theorem check_sound (row : Nat → Nat) (width bound : Nat) (a : Nat → Bool)
    (prior : ∀ j < bound, Sat a (row j)) (dead : Nat)
    (hdead : ¬ Sat a dead) (hs : List Nat) (final : Nat) :
    check row width bound dead hs final = false := by
  induction hs generalizing dead with
  | nil =>
    change decide _ = false
    apply decide_eq_false
    rintro ⟨hj,sub⟩
    obtain ⟨k,hk,lit⟩ := prior _ hj
    exact hdead ⟨k,subBit sub hk,lit⟩
  | cons h hs ih =>
    let j := h >>> width
    let u := h % (1 <<< width)
    change (decide (j < bound ∧ row j &&& (dead ||| singleton u) = row j) && _) = false
    by_cases ok : j < bound ∧ row j &&& (dead ||| singleton u) = row j
    · simp only [ok,decide_true,Bool.true_and]
      apply ih
      obtain ⟨k,hk,lit⟩ := prior _ ok.1
      have atU := subBit ok.2 hk
      simp only [Nat.testBit_or,oneBit,Bool.or_eq_true,decide_eq_true_eq] at atU
      rcases atU with falsified | same
      · exact False.elim (hdead ⟨_,falsified,lit⟩)
      · subst k
        rintro ⟨t,mem,ht⟩
        simp only [Nat.testBit_or,oneBit,Bool.or_eq_true,decide_eq_true_eq] at mem
        rcases mem with old | new
        · exact hdead ⟨_,old,ht⟩
        · exact toggle _ _ lit (new ▸ ht)
    · simp [ok]

def pass (row : Nat → Nat) (width i : Nat) (s : Step) : Bool :=
  check row width i (row i) s.hints s.conflict

theorem learned (a : Nat → Bool) (row : Nat → Nat) (width i : Nat) (s : Step)
    (ok : pass row width i s = true) (prior : ∀ j < i, Sat a (row j)) : Sat a (row i) := by
  apply Classical.byContradiction
  intro no
  have err := check_sound row width i a prior _ no s.hints s.conflict
  change check row width i (row i) s.hints s.conflict = true at ok
  rw [err] at ok
  contradiction

/-- Shards may verify contiguous learned rows independently. Their proof
combines solely by well-founded induction on strictly earlier row IDs. -/
theorem replay (a : Nat → Bool) (row : Nat → Nat) (width start stop : Nat) (witness : Nat → Step)
    (initial : ∀ i < start, Sat a (row i))
    (checks : ∀ i, start ≤ i → i < stop → pass row width i (witness i) = true)
    (i : Nat) (h : i < stop) : Sat a (row i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < start
    · exact initial _ hi
    · exact learned a row width _ _ (checks i (Nat.le_of_not_lt hi) h)
        (fun j hj => ih j hj (Nat.lt_trans hj h))

/-- Bounded Boolean certificate for an interval of learned rows. -/
def batch (row : Nat → Nat) (width : Nat) (witness : Nat → Step) (first count : Nat) : Bool :=
  (List.range count).all fun n => pass row width (first+n) (witness (first+n))

theorem batch_at {row : Nat → Nat} {width : Nat} {witness : Nat → Step} {first count : Nat}
    (ok : batch row width witness first count = true) {i : Nat} (lo : first ≤ i) (hi : i < first+count) :
    pass row width i (witness i) = true := by
  have n : i - first < count := by omega
  simpa only [Nat.add_sub_of_le lo] using List.all_eq_true.mp ok (i-first) (List.mem_range.mpr n)

theorem empty_unsatisfied (a : Nat → Bool) : ¬Sat a 0 := by simp [Sat]

#print axioms replay
end Census.BitRup
