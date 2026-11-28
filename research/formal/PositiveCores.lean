import PositiveTape

/-! A contradiction from a small set of options is checked once. Every
larger marking containing that set is excluded. The compact search tape
only points to a core and tests inclusion using a bitwise intersection. -/
namespace Census.PositiveSearch

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def optionMask : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| optionMask is

private theorem bit_mem (x : Nat) (ids : List Nat) :
    (optionMask ids).testBit x = true ↔ x ∈ ids := by
  induction ids with
  | nil => simp [optionMask]
  | cons i is ih =>
    simp only [optionMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons,ih]
    rw [@eq_comm Nat i x]

private theorem mask_inclusion (a b : List Nat) :
    optionMask a &&& optionMask b = optionMask a ↔ ∀ i ∈ a, i ∈ b := by
  constructor
  · intro h i hi
    have ha := (bit_mem i a).mpr hi
    have bits := congrArg (fun z : Nat => z.testBit i) h
    apply (bit_mem i b).mp
    simpa [ha] using bits
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases ha : (optionMask a).testBit i
    · simp [ha]
    · have hb := (bit_mem i b).mpr (h i ((bit_mem i a).mp ha))
      simp [ha,hb]

def Forbidden (p : Problem) (mask : Nat) : Prop :=
  ∀ out, mask &&& optionMask out = mask → valid p out = false

structure Core where
  ids : List Nat
  failure : Reason

def checkBlock (p : Problem) (masks : Array Nat) (cores : Array Core) : Bool :=
  (List.range masks.size).all fun i => cores[i]?.any fun c =>
    (optionMask c.ids == masks[i]!) && bad p c.ids c.failure

def GoodBlock (p : Problem) (masks : Array Nat) : Prop :=
  ∀ (i m : Nat), masks[i]? = some m → Forbidden p m

theorem block_sound (p : Problem) (hp : clean p = true) (masks : Array Nat) (cores : Array Core)
    (ok : checkBlock p masks cores = true) : GoodBlock p masks := by
  intro i m hm
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hm
  have proof := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  cases hh : cores[i]? with
  | none => simp [hh] at proof
  | some c =>
    simp only [hh,Option.any_some,Bool.and_eq_true,beq_iff_eq] at proof
    have eq : optionMask c.ids = masks[i] := by simpa [hi] using proof.1
    intro out h
    rw [← eq] at h
    exact illegal_superset hp ((mask_inclusion _ _).mp h) c.failure proof.2

def coreAt (book : Array (Array Nat)) (i : Nat) : Option Nat := do
  let block ← book[i / 32]?
  block[i % 32]?

def GoodBook (p : Problem) (book : Array (Array Nat)) : Prop :=
  ∀ b ∈ book.toList, GoodBlock p b

private theorem read_forbidden (p : Problem) (book : Array (Array Nat))
    (good : GoodBook p book) (i m : Nat) (hm : coreAt book i = some m) :
    Forbidden p m := by
  cases hb : book[i / 32]? with
  | none => simp [coreAt,hb] at hm
  | some b =>
    exact good b (by simpa using Array.mem_of_getElem? hb) _ _ (by simpa [coreAt,hb] using hm)

def rejectsCore (book : Array (Array Nat)) (code mask : Nat) : Bool :=
  code % 4 == 2 && (coreAt book (code / 4)).any fun m => m &&& mask == m

private theorem blocked {p : Problem} {book : Array (Array Nat)} (hg : GoodBook p book)
    (rs : List (List Nat)) (ids : List Nat) (code : Nat)
    (h : rejectsCore book code (optionMask ids) = true) :
    (selections rs ids).filter (valid p) = [] := by
  simp only [rejectsCore,Bool.and_eq_true] at h
  cases he : coreAt book (code / 4) with
  | none => simp [he] at h
  | some m =>
    have hm : m &&& optionMask ids = m := by simpa [he] using h.2
    apply List.filter_eq_nil_iff.mpr
    intro out ho hv
    have subset := (mask_inclusion ids out).mpr (contains_prefix ho)
    have trans : m &&& optionMask out = m := calc
      _ = (m &&& optionMask ids) &&& optionMask out := congrArg (· &&& optionMask out) hm.symm
      _ = m &&& (optionMask ids &&& optionMask out) := Nat.and_assoc ..
      _ = m := by rw [subset,hm]
    have no := read_forbidden p book hg _ _ he out trans
    simp_all

def runCores (p : Problem) (book : Array (Array Nat)) (t : Tape) :
    List (List Nat) → List Nat → Nat → Nat → List (List Nat)
  | [], ids, mask, pos =>
    if rejectsCore book (t.read pos) mask then [] else if valid p ids then [ids] else []
  | r::rs, ids, mask, pos =>
    let code := t.read pos
    if rejectsCore book code mask then [] else
    if r.any (fun i => ids.contains i) then runCores p book t rs ids mask pos
    else r.flatMap (fun i => runCores p book t rs (i::ids) (2^i ||| mask) (code / 4 + r.idxOf i))

theorem runCores_eq (p : Problem) (book : Array (Array Nat)) (hg : GoodBook p book)
    (t : Tape) (rs : List (List Nat)) (ids : List Nat) (pos : Nat) :
    runCores p book t rs ids (optionMask ids) pos = (selections rs ids).filter (valid p) := by
  induction rs generalizing ids pos with
  | nil =>
    cases hh : rejectsCore book (t.read pos) (optionMask ids)
    · cases hv : valid p ids <;> simp [runCores,hh,selections,hv,List.filter]
    · rw [runCores,if_pos hh,blocked hg _ _ _ hh]
  | cons r rs ih =>
    cases hh : rejectsCore book (t.read pos) (optionMask ids)
    · by_cases hit : r.any (fun i => ids.contains i) = true
      · simpa only [runCores,hh,Bool.false_eq_true,if_false,selections,if_pos hit] using ih ids pos
      · simp only [runCores,hh,Bool.false_eq_true,if_false,selections,if_neg hit,List.filter_flatMap]
        congr 1
        funext i
        exact ih _ _
    · rw [runCores,if_pos hh,blocked hg _ _ _ hh]

#print axioms block_sound
#print axioms runCores_eq
end Census.PositiveSearch
