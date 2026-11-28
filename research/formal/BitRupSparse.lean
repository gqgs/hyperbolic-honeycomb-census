import BitRup
namespace Census.BitRup.Sparse

/-! Sparse antecedents and an arithmetically updated falsified-literal
bit mask. Arithmetic division and powers admit primitive kernel reduction.
The proposed unit literal is supplied by the certificate. -/
def has (m k : Nat) := decide (m / 2^k % 2 = 1)
def put (m k : Nat) := 2^k * (2 * (m / 2^(k+1)) + 1) + m % 2^k

private theorem has_eq (m k : Nat) : has m k = m.testBit k :=
  Nat.testBit_eq_decide_div_mod_eq.symm

private theorem put_bit (m k j : Nat) :
    (put m k).testBit j = (decide (k=j) || m.testBit j) := by
  rw [put,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt m (Nat.two_pow_pos k))]
  by_cases low : j < k
  · simp [low,(Nat.ne_of_gt low)]
  · rw [if_neg low]
    by_cases same : k = j
    · subst j
      simp [Nat.testBit_zero,Nat.add_mod]
    · let t := j-(k+1)
      have a : j-k=t+1 := by dsimp [t]; omega
      have b : t+(k+1)=j := by dsimp [t]; omega
      rw [a,Nat.testBit_succ]
      have div (z : Nat) : (2*z+1)/2 = z := by omega
      simp [div,Nat.testBit_div_two_pow,b,same]

def bits (c : List Nat) := c.foldr (fun k m => put m k) 0
def Satisfies (a : Nat → Bool) (c : List Nat) := ∃ k ∈ c, Lit a k

theorem bit_mem (c : List Nat) (k : Nat) : (bits c).testBit k = true ↔ k ∈ c := by
  induction c with
  | nil => simp [bits]
  | cons l ls ih =>
    change (put (bits ls) l).testBit k = true ↔ _
    rw [put_bit,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem sat_bits (a : Nat → Bool) (c : List Nat) : Sat a (bits c) ↔ Satisfies a c := by
  simp only [Sat,Satisfies,bit_mem]

private theorem flip_false (a : Nat → Bool) (k : Nat) (lit : Lit a k) : ¬Lit a (flip k) := by
  have q : k%2<2 := Nat.mod_lt _ (by decide)
  by_cases even : k%2=0
  · have d : (k+1)/2=k/2 := by omega
    have odd : (k+1)%2=1 := by omega
    simp [Lit,flip,even,d,odd] at lit ⊢
    simpa using lit
  · have d : (k-1)/2=k/2 := by omega
    have zero : (k-1)%2=0 := by omega
    have odd : k%2=1 := by omega
    simp [Lit,flip,d,odd,zero] at lit ⊢
    simpa using lit

def advance (row : Nat → List Nat) (base bound dead : Nat) : List Nat → Option Nat
  | [] => some dead
  | h::hs =>
    let j := h/base
    let u := h%base
    if j < bound && (row j).all (fun k => k==u || has dead k) then
      advance row base bound (put dead (flip u)) hs
    else none

theorem advance_sound (a : Nat → Bool) (row : Nat → List Nat) (base bound : Nat)
    (prior : ∀ j < bound, Satisfies a (row j)) (hs : List Nat) (dead post : Nat)
    (before : ¬ Sat a dead) (ok : advance row base bound dead hs = some post) : ¬ Sat a post := by
  induction hs generalizing dead with
  | nil =>
    change some dead = some post at ok
    simpa only [Option.some.inj ok] using before
  | cons h hs ih =>
    change (if (decide ((h/base)<bound) && (row (h/base)).all (fun k => k==h%base || has dead k)) then
      advance row base bound (put dead (flip (h%base))) hs else none) = some post at ok
    split at ok
    next good =>
      have ⟨lt,tests⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨k,inRow,lit⟩ := prior _ (of_decide_eq_true lt)
      have test := List.all_eq_true.mp tests k inRow
      simp only [Bool.or_eq_true,beq_iff_eq,has_eq] at test
      apply ih _ _ ok
      rintro ⟨n,mem,ln⟩
      rw [put_bit] at mem
      rcases test with unit | known
      · rcases Bool.or_eq_true_iff.mp mem with eq | old
        · exact flip_false _ _ (unit ▸ lit) ((of_decide_eq_true eq).symm ▸ ln)
        · exact before ⟨n,old,ln⟩
      · exact before ⟨k,known,lit⟩
    next => contradiction

def pass (row : Nat → List Nat) (base id : Nat) (step : Step) : Bool :=
  match advance row base id (bits (row id)) step.hints with
  | none => false
  | some dead => step.conflict < id && (row step.conflict).all (has dead)

theorem learned (a : Nat → Bool) (row : Nat → List Nat) (base id : Nat) (s : Step)
    (ok : pass row base id s=true) (prior : ∀ j<id, Satisfies a (row j)) : Satisfies a (row id) := by
  apply Classical.byContradiction
  intro no
  unfold pass at ok
  split at ok
  next => contradiction
  next dead how =>
    obtain ⟨lt,allFalse⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨k,mem,lit⟩ := prior _ (of_decide_eq_true lt)
    apply advance_sound a row base id prior s.hints _ _ (fun h => no ((sat_bits _ _).mp h)) how
    exact ⟨k,(has_eq _ _ ▸ List.all_eq_true.mp allFalse k mem),lit⟩

theorem replay (a : Nat → Bool) (row : Nat → List Nat) (base first stop : Nat) (s : Nat → Step)
    (initial : ∀ i < first, Satisfies a (row i))
    (checks : ∀ i, first ≤ i → i < stop → pass row base i (s i)=true) (i : Nat) (hi : i<stop) :
    Satisfies a (row i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<first
    · exact initial _ h
    · exact learned a row base _ _ (checks i (Nat.le_of_not_lt h) hi) (fun j hj => ih j hj (Nat.lt_trans hj hi))

/-- Once a fragment has certified its final mask, discard its reduction
history and reuse the small literal at the start of the next fragment. -/
theorem finish_conflict (a : Nat → Bool) (row : Nat → List Nat) (id : Nat)
    (prior : ∀ j<id, Satisfies a (row j)) (dead final : Nat) (no : ¬ Sat a dead)
    (ok : (decide (final<id) && (row final).all (has dead)) = true) : False := by
  obtain ⟨lt,chk⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨k,mem,lit⟩ := prior _ (of_decide_eq_true lt)
  exact no ⟨k,has_eq _ _ ▸ List.all_eq_true.mp chk k mem,lit⟩

def batch (row : Nat → List Nat) (base : Nat) (witness : Nat → Step) (first count : Nat) : Bool :=
  (List.range count).all fun n => pass row base (first+n) (witness (first+n))

theorem batch_at {row : Nat → List Nat} {base : Nat} {witness : Nat → Step} {first count : Nat}
    (ok : batch row base witness first count = true) {i : Nat} (lo : first ≤ i) (hi : i < first+count) :
    pass row base i (witness i) = true := by
  have n : i - first < count := by omega
  simpa only [Nat.add_sub_of_le lo] using List.all_eq_true.mp ok (i-first) (List.mem_range.mpr n)

#print axioms replay
end Census.BitRup.Sparse
