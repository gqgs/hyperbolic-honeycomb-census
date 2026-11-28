import BitRupSparse
import Init.Data.Nat.Coprime

/-! Divisibility encoding of a RUP clause. Distinct literals get pairwise
coprime integer tokens. Multiplication adds a known falsified literal.
Divisibility of clause products tests every literal of an antecedent at once. -/
namespace Census.BitRup.Coprime

structure Tokens where
  size : Nat
  token : Nat → Nat
  large : ∀ k < size, 1 < token k
  separate : ∀ k < size, ∀ j < size, k ≠ j → Nat.Coprime (token k) (token j)

def tokenPrefix (token : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => tokenPrefix token n * token n

theorem prefix_dvd (token : Nat → Nat) (j n : Nat) (lt : j < n) :
    token j ∣ tokenPrefix token n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | rfl
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_right ..)
    · exact Nat.dvd_mul_left ..

def tokenCheck (token : Nat → Nat) (size : Nat) : Bool :=
  (List.range size).all fun j => decide (1 < token j ∧ Nat.Coprime (token j) (tokenPrefix token j))

def checkedTokens (token : Nat → Nat) (size : Nat) (ok : tokenCheck token size = true) : Tokens where
  size := size
  token := token
  large k bound := (of_decide_eq_true (List.all_eq_true.mp ok k (List.mem_range.mpr bound))).1
  separate k kb j jb ne := by
    have sep (a b : Nat) (h : a < b) (bound : b < size) : Nat.Coprime (token b) (token a) :=
      ((of_decide_eq_true (List.all_eq_true.mp ok b (List.mem_range.mpr bound))).2).coprime_dvd_right
        (prefix_dvd token a b h)
    by_cases lt : j < k
    · exact sep j k lt kb
    · exact (sep k j (by omega) jb).symm

def encode (d : Tokens) : List Nat → Nat
  | [] => 1
  | j::c => d.token j * encode d c

theorem dvd_encoded (d : Tokens) (c : List Nat) (bounds : ∀ j ∈ c, j < d.size)
    (k : Nat) (kb : k < d.size) : d.token k ∣ encode d c ↔ k ∈ c := by
  induction c with
  | nil =>
    simp only [encode,Nat.dvd_one,List.not_mem_nil,iff_false]
    have := d.large k kb
    omega
  | cons j c ih =>
    have tail := ih (fun i hi => bounds i (List.mem_cons_of_mem j hi))
    rw [List.mem_cons,encode]
    by_cases eq : k=j
    · subst j
      exact ⟨fun _ => Or.inl rfl,fun _ => Nat.dvd_mul_right ..⟩
    · have cop := d.separate k kb j (bounds j (List.mem_cons_self ..)) eq
      exact ⟨fun h => Or.inr (tail.mp (cop.dvd_of_dvd_mul_left h)),fun h =>
        Nat.dvd_trans (tail.mpr (h.resolve_left eq)) (Nat.dvd_mul_left ..)⟩

def Sat (d : Tokens) (a : Nat → Bool) (m : Nat) := ∃ k < d.size, d.token k ∣ m ∧ Lit a k

theorem sat_encoded (d : Tokens) (a : Nat → Bool) (c : List Nat) (bound : ∀ j ∈ c, j < d.size) :
    Sat d a (encode d c) ↔ Sparse.Satisfies a c := by
  constructor
  · rintro ⟨k,hk,hd,lit⟩
    exact ⟨k,(dvd_encoded d c bound k hk).mp hd,lit⟩
  · rintro ⟨k,hk,lit⟩
    exact ⟨k,bound k hk,(dvd_encoded d c bound k (bound k hk)).mpr hk,lit⟩

private theorem flipped (a : Nat → Bool) (k : Nat) (active : Lit a k) : ¬Lit a (flip k) := by
  have rem := Nat.mod_lt k (by decide : 0 < 2)
  by_cases e : k%2=0
  · have same : (k+1)/2=k/2 := by omega
    have odd : (k+1)%2=1 := by omega
    simpa [Lit,flip,e,same,odd] using active
  · have same : (k-1)/2=k/2 := by omega
    have even : (k-1)%2=0 := by omega
    have odd : k%2=1 := by omega
    simpa [Lit,flip,e,same,even,odd] using active

private theorem add_false (d : Tokens) (a : Nat → Bool) (dead u : Nat) (bound : u < d.size)
    (no : ¬ Sat d a dead) (inactive : ¬ Lit a u) : ¬ Sat d a (dead*d.token u) := by
  rintro ⟨k,kb,kd,lit⟩
  by_cases e : k=u
  · exact inactive (e ▸ lit)
  · exact no ⟨k,kb,(d.separate k kb u bound e).dvd_of_dvd_mul_right kd,lit⟩

def test (size : Nat) (token row : Nat → Nat) (base limit : Nat) (last : Nat) :
    Nat → List Nat → Bool
  | dead, [] => decide (last < limit ∧ row last ∣ dead)
  | dead, h::hs =>
    let j := h/base
    let u := h%base
    decide (j < limit ∧ u < size ∧ flip u < size ∧ row j ∣ dead*token u) &&
      test size token row base limit last (dead*token (flip u)) hs

theorem test_sound (d : Tokens) (row : Nat → Nat) (a : Nat → Bool) (base limit last : Nat)
    (prior : ∀ j < limit, Sat d a (row j)) (hints : List Nat) (dead : Nat)
    (before : ¬Sat d a dead) (ok : test d.size d.token row base limit last dead hints = true) : False := by
  induction hints generalizing dead with
  | nil =>
    obtain ⟨lt,div⟩ := of_decide_eq_true ok
    obtain ⟨k,kb,kd,lit⟩ := prior _ lt
    exact before ⟨k,kb,Nat.dvd_trans kd div,lit⟩
  | cons h hs ih =>
    change (decide (h/base<limit ∧ h%base<d.size ∧ flip (h%base)<d.size ∧
      row (h/base) ∣ dead*d.token (h%base)) && _) = true at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lt,ub,fb,div⟩ := of_decide_eq_true first
    obtain ⟨k,kb,kd,lit⟩ := prior _ lt
    by_cases e : k=h%base
    · exact ih _ (add_false d a _ _ fb before (flipped a _ (e ▸ lit))) rest
    · exact before ⟨k,kb,(d.separate k kb _ ub e).dvd_of_dvd_mul_right (Nat.dvd_trans kd div),lit⟩

theorem learned (d : Tokens) (row : Nat → Nat) (a : Nat → Bool) (base i : Nat)
    (s : Step) (prior : ∀ j < i, Sat d a (row j))
    (ok : test d.size d.token row base i s.conflict (row i) s.hints = true) :
    Sat d a (row i) := Classical.byContradiction fun no =>
  test_sound d row a base i s.conflict prior s.hints _ no ok

#print axioms learned
end Census.BitRup.Coprime

namespace Census.BitRup.Coprime

def rowsOK (f : Nat → Bool) (start n : Nat) := (List.range n).all (fun j => f (start+j))

theorem row_join (f : Nat → Bool) (s a b : Nat)
    (x : rowsOK f s a = true) (y : rowsOK f (s+a) b = true) : rowsOK f s (a+b) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  by_cases l : j<a
  · exact List.all_eq_true.mp x j (List.mem_range.mpr l)
  · have eq : s+a+(j-a)=s+j := by omega
    simpa only [eq] using List.all_eq_true.mp y (j-a) (List.mem_range.mpr (by omega))

theorem row_at (f : Nat → Bool) (n j : Nat) (ok : rowsOK f 0 n = true) (hj : j<n) :
    f j = true := by simpa using List.all_eq_true.mp ok j (List.mem_range.mpr hj)

def tokenRow (t accum : Nat → Nat) (i : Nat) :=
  decide (1 < t i ∧ Nat.Coprime (t i) (accum i) ∧ accum (i+1) = accum i * t i)

def tokensFromAccum (t accum : Nat → Nat) (n : Nat) (start : accum 0 = 1)
    (ok : rowsOK (tokenRow t accum) 0 n = true) : Tokens :=
  checkedTokens t n (by
    have eq (j : Nat) (hb : j≤n) : accum j = tokenPrefix t j := by
      induction j with
      | zero => exact start
      | succ j ih =>
        have e := (of_decide_eq_true (row_at _ _ j ok (by omega))).2.2
        rw [e,ih (by omega),tokenPrefix]
    apply List.all_eq_true.mpr
    intro j hj
    have h := (of_decide_eq_true (row_at _ _ j ok (List.mem_range.mp hj)))
    apply decide_eq_true
    exact ⟨h.1,eq j (by have := List.mem_range.mp hj;omega) ▸ h.2.1⟩)

end Census.BitRup.Coprime
