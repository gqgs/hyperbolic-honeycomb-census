import BitRupSparse

namespace Census.BitRup.Lanes

/-- One base-2^w digit per propagation, least significant digit first. -/
def column {α : Type} (w : Nat) (value : α → Nat) : List α → Nat
  | [] => 0
  | h::hs => value h + 2^w * column w value hs

def lane (w : Nat) : Nat → Nat → Nat
  | 0, z => z % (2^w)
  | i+1, z => lane w i (z / (2^w))

private theorem col_head {α : Type} (w : Nat) (h : α) (value : α → Nat) (hs : List α)
    (small : value h < 2^w) :
    column w value (h::hs) % 2^w = value h := by
  simp [column,Nat.mod_eq_of_lt small]

private theorem col_tail {α : Type} (w : Nat) (h : α) (value : α → Nat) (hs : List α)
    (small : value h < 2^w) :
    column w value (h::hs) / 2^w = column w value hs := by
  rw [column,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt small,Nat.zero_add]

private theorem and_div (a b w : Nat) :
    (a &&& b) / 2^w = (a/2^w) &&& (b/2^w) := by
  simpa only [←Nat.shiftRight_eq_div_pow] using (Nat.shiftRight_and_distrib (a:=a) (b:=b) (i:=w))

private theorem or_div (a b w : Nat) :
    (a ||| b) / 2^w = (a/2^w) ||| (b/2^w) := by
  simpa only [←Nat.shiftRight_eq_div_pow] using (Nat.shiftRight_or_distrib (a:=a) (b:=b) (i:=w))

/-- One packed containment proves the per-event containment for an arbitrary
ordered stream. Each of its three columns has bounded unsigned digits. -/
theorem subset_columns {α : Type} (w : Nat) (xs : List α) (a b c : α → Nat)
    (small : ∀ x ∈ xs, a x < 2^w ∧ b x < 2^w ∧ c x < 2^w)
    (eq : column w a xs &&& (column w b xs ||| column w c xs) = column w a xs) :
    ∀ x ∈ xs, a x &&& (b x ||| c x) = a x := by
  induction xs with
  | nil => simp
  | cons h hs ih =>
    obtain ⟨aa,bb,cc⟩ := small h (List.mem_cons_self ..)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · have head := congrArg (fun n => n%2^w) eq
      simpa only [Nat.and_mod_two_pow,Nat.or_mod_two_pow,col_head _ _ _ _ aa,
        col_head _ _ _ _ bb,col_head _ _ _ _ cc] using head
    · have rest := congrArg (fun n => n/2^w) eq
      apply ih (fun k hk => small k (List.mem_cons_of_mem _ hk)) _ _ tail
      simpa only [and_div,or_div,col_tail _ _ _ _ aa,col_tail _ _ _ _ bb,
        col_tail _ _ _ _ cc] using rest

theorem flipped (a : Nat → Bool) (k : Nat) (active : Lit a k) : ¬Lit a (flip k) := by
  have rem := Nat.mod_lt k (by decide : 0 < 2)
  by_cases e : k%2=0
  · have same : (k+1)/2=k/2 := by omega
    have odd : (k+1)%2=1 := by omega
    simpa [Lit,flip,e,same,odd] using active
  · have same : (k-1)/2=k/2 := by omega
    have even : (k-1)%2=0 := by omega
    have odd : k%2=1 := by omega
    simpa [Lit,flip,e,same,even,odd] using active

theorem subset_bit {x y k : Nat} (eq : x &&& y = x) (mem : x.testBit k=true) :
    y.testBit k=true := by
  have both := congrArg (fun n : Nat => n.testBit k) eq
  simpa only [Nat.testBit_and,mem,Bool.true_and] using both

private theorem one_unit (a : Nat → Bool) (row u before after : Nat)
    (holds : Sat a row) (no : ¬Sat a before)
    (input : row &&& (before ||| 2^u) = row)
    (update : after &&& (before ||| 2^(flip u)) = after) : ¬Sat a after := by
  obtain ⟨k,hk,lit⟩ := holds
  have active : Lit a u := by
    have h := subset_bit input hk
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact h.elim (fun old => False.elim (no ⟨k,old,lit⟩)) (fun eq => eq.symm ▸ lit)
  rintro ⟨k,hk,lit⟩
  have h := subset_bit update hk
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h.elim (fun old => no ⟨k,old,lit⟩) (fun eq => flipped a u active (eq.symm ▸ lit))

def priorCol (row : Nat → Nat) (base : Nat) (h : Nat) := row (h/base)
def unitCol (base : Nat) (h : Nat) := 2^(h%base)
def flipCol (base : Nat) (h : Nat) := 2^(flip (h%base))

/-- All rows and all transitions in the fragment are checked by two packed
containment equalities. The post-state is allowed to forget falsified bits. -/
theorem packed_sound (a : Nat → Bool) (row : Nat → Nat) (w base lim : Nat)
    (bounded : ∀ j < lim, row j < 2^w) (prior : ∀ j < lim, Sat a (row j))
    (hs : List Nat) (z : Nat)
    (ids : ∀ h ∈ hs, h/base < lim ∧ h%base < w ∧ flip (h%base) < w)
    (before : ¬Sat a (lane w 0 z))
    (input : (column w (priorCol row base) hs) &&& (z ||| column w (unitCol base) hs) =
      column w (priorCol row base) hs)
    (update : (z/2^w) &&& (z ||| column w (flipCol base) hs) = z/2^w) :
    ¬Sat a (lane w hs.length z) := by
  induction hs generalizing z with
  | nil => exact before
  | cons h hs ih =>
    obtain ⟨lt,ub,fb⟩ := ids h (List.mem_cons_self ..)
    have rb : priorCol row base h < 2^w := bounded _ lt
    have pu : unitCol base h < 2^w := Nat.pow_lt_pow_right (by decide) ub
    have pf : flipCol base h < 2^w := Nat.pow_lt_pow_right (by decide) fb
    have i0 := congrArg (fun k => k % 2^w) input
    have u0 := congrArg (fun k => k % 2^w) update
    simp only [Nat.and_mod_two_pow,Nat.or_mod_two_pow,col_head _ _ _ _ rb,col_head _ _ _ _ pu] at i0
    simp only [Nat.and_mod_two_pow,Nat.or_mod_two_pow,col_head _ _ _ _ pf] at u0
    have later := one_unit a (row (h/base)) (h%base) _ _ (prior _ lt) before i0 u0
    apply ih (z/2^w) (fun t ht => ids t (List.mem_cons_of_mem _ ht)) later
    · have htail := congrArg (fun k => k / 2^w) input
      simpa only [and_div,or_div,col_tail _ _ _ _ rb,col_tail _ _ _ _ pu] using htail
    · have htail := congrArg (fun k => k / 2^w) update
      simpa only [and_div,or_div,col_tail _ _ _ _ pf] using htail

structure Packet where
  hints : List Nat
  after : Nat

/-- Reconstruct all accumulated false masks by ordinary convolution with
1+B+...+B^n. The semantic theorem separately checks the resulting lanes,
including their first and last states; it imposes no trust in the formula. -/
def check (w base lim : Nat) (row : Nat → Nat) (before : Nat) (p : Packet) : Bool :=
  let b := 2^w
  let n := p.hints.length
  let f := column w (flipCol base) p.hints
  let modulus := b^(n+1)
  let rep := (modulus-1)/(b-1)
  let z := ((before + b*f)*rep) % modulus
  let x := column w (priorCol row base) p.hints
  let u := column w (unitCol base) p.hints
  p.hints.all (fun h => decide (h/base<lim ∧ h%base<w ∧ flip (h%base)<w)) &&
    decide (lane w 0 z = before ∧ lane w n z = p.after ∧
      x &&& (z ||| u) = x ∧ (z/b) &&& (z ||| f) = z/b)

theorem check_sound (a : Nat → Bool) (row : Nat → Nat) (w base lim : Nat)
    (bounds : ∀ j < lim, row j < 2^w) (prior : ∀ j < lim, Sat a (row j))
    (before : Nat) (p : Packet) (no : ¬Sat a before) (ok : check w base lim row before p = true) :
    ¬ Sat a p.after := by
  unfold check at ok
  obtain ⟨hs,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨start,finish,inp,upd⟩ := of_decide_eq_true h
  rw [←finish]
  exact packed_sound a row w base lim bounds prior p.hints _ (fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp hs j hj)) (by rw [start]; exact no) inp upd

/-- Extract an arbitrary digit without walking the preceding digits. -/
def digit (w i z : Nat) := (z / (2^(w*i))) % 2^w

theorem lane_eq_digit (w i z : Nat) : lane w i z = digit w i z := by
  induction i generalizing z with
  | zero => simp [lane,digit]
  | succ i ih =>
    rw [lane,ih]
    simp only [digit,Nat.div_div_eq_div_mul,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^w)]

/-- One equality binds all indexed lookups to an immutable table. The IDs
may repeat or be reordered. Width bounds prevent a carry into another row. -/
theorem projected (w : Nat) (row : Nat → Nat) (ids : List Nat)
    (small : ∀ j ∈ ids, row j < 2^w) (payload : Nat)
    (eq : column w row ids = payload) (i j : Nat) (hit : ids[i]? = some j) :
    digit w i payload = row j := by
  rw [←eq,←lane_eq_digit]
  clear eq payload
  induction ids generalizing i with
  | nil => simp at hit
  | cons h hs ih =>
    cases i with
    | zero =>
      obtain rfl : h=j := Option.some.inj hit
      exact col_head _ _ _ _ (small _ (List.mem_cons_self ..))
    | succ i =>
      rw [lane,col_tail _ _ _ _ (small _ (List.mem_cons_self ..))]
      exact ih (fun k hk => small k (List.mem_cons_of_mem h hk)) i hit

def pageOK (w size : Nat) (orig payload : Nat → Nat) (p : Nat) :=
  let row := fun k => orig (p*size+k)
  (List.range size).all (fun k => decide (row k < 2^w)) &&
    decide (column w row (List.range size) = payload p)

theorem page_entry (w size : Nat) (orig payload : Nat → Nat) (p k : Nat) (bound : k<size)
    (ok : pageOK w size orig payload p = true) :
    digit w k (payload p) = orig (p*size+k) ∧ orig (p*size+k) < 2^w := by
  obtain ⟨small,eq⟩ := Bool.and_eq_true_iff.mp ok
  have small' (j : Nat) (hj : j ∈ List.range size) : orig (p*size+j)<2^w :=
    of_decide_eq_true (List.all_eq_true.mp small j hj)
  exact ⟨projected w (fun i => orig (p*size+i)) _ small' _ (of_decide_eq_true eq) k k
    (List.getElem?_range bound), small' k (List.mem_range.mpr bound)⟩

def digits (radix : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z%radix) :: digits radix n (z/radix)

def autoTrace (w base lim radix : Nat) (row : Nat → Nat) (final : Nat) :
    Nat → List Nat → Bool
  | before, [] => decide (final < lim ∧ row final &&& before = row final)
  | before, h::hs =>
    let hints := digits radix (h%256) (h/256)
    let after := before + hints.foldl (fun m v => m + flipCol base v) 0
    check w base lim row before ⟨hints,after⟩ && autoTrace w base lim radix row final after hs

theorem auto_learned (a : Nat → Bool) (row : Nat → Nat) (w base lim radix final : Nat)
    (bounds : ∀ j < lim, row j < 2^w) (prior : ∀ j < lim, Sat a (row j))
    (hs : List Nat) (ok : autoTrace w base lim radix row final (row lim) hs = true) :
    Sat a (row lim) := by
  apply Classical.byContradiction
  intro bad
  generalize eq : row lim = before at ok
  rw [eq] at bad
  clear eq
  induction hs generalizing before with
  | nil =>
    obtain ⟨lt,sub⟩ := of_decide_eq_true ok
    obtain ⟨k,hk,lit⟩ := prior _ lt
    exact bad ⟨k,subset_bit sub hk,lit⟩
  | cons h hs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact ih _ (check_sound a row w base lim bounds prior _ _ bad first) rest

def table (w pageSize : Nat) (payload : Nat → Nat) (i : Nat) :=
  digit w (i % pageSize) (payload (i/pageSize))

def rowTest (w base first radix : Nat) (row : Nat → Nat) (entry : Nat → List Nat × Nat)
    (j : Nat) :=
  let p := entry j
  autoTrace w base (first+j) radix row p.2 (row (first+j)) p.1

def segment (f : Nat → Bool) (start n : Nat) := (List.range n).all (fun j => f (start+j))

theorem segment_join (f : Nat → Bool) (s a b : Nat)
    (x : segment f s a = true) (y : segment f (s+a) b = true) : segment f s (a+b) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  by_cases lo : j<a
  · exact List.all_eq_true.mp x j (List.mem_range.mpr lo)
  · have eq : s+a+(j-a)=s+j := by omega
    simpa only [eq] using List.all_eq_true.mp y (j-a) (List.mem_range.mpr (by omega))

theorem segment_at (f : Nat → Bool) (n j : Nat) (ok : segment f 0 n = true) (hj : j<n) :
    f j = true := by simpa using List.all_eq_true.mp ok j (List.mem_range.mpr hj)

theorem refutation (raw : Nat → List Nat) (payload : Nat → Nat) (entry : Nat → List Nat × Nat)
    (w base radix size pages first stop : Nat) (size_pos : 0<size) (leaf : first<stop)
    (room : stop≤pages*size)
    (links : ∀ p < pages, pageOK w size (fun i => Sparse.bits (raw i)) payload p = true)
    (checks : ∀ j < stop-first, rowTest w base first radix (table w size payload) entry j = true)
    (empty : raw (stop-1) = []) (a : Nat → Bool) (init : ∀ i < first, Sparse.Satisfies a (raw i)) :
    False := by
  let row := table w size payload
  have link (i : Nat) (hi : i<stop) : row i = Sparse.bits (raw i) ∧ row i < 2^w := by
    have page : i/size<pages := (Nat.div_lt_iff_lt_mul size_pos).mpr (Nat.lt_of_lt_of_le hi room)
    have h := page_entry w size (fun j => Sparse.bits (raw j)) payload _ _
      (Nat.mod_lt i size_pos) (links _ page)
    rw [Nat.div_add_mod'] at h
    refine ⟨h.1,?_⟩
    change digit w (i%size) (payload (i/size)) < 2^w
    rw [h.1]
    exact h.2
  have holds (i : Nat) (hi : i<stop) : Sat a (row i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases src : i<first
      · rw [(link i hi).1,Sparse.sat_bits]
        exact init i src
      · let j := i-first
        have eq : first+j=i := by dsimp [j]; omega
        have lim : j<stop-first := by dsimp [j]; omega
        apply auto_learned a row w base i radix (entry j).2
          (fun k hk => (link k (Nat.lt_trans hk hi)).2)
          (fun k hk => ih k hk (Nat.lt_trans hk hi)) (entry j).1
        simpa only [rowTest,eq,row] using checks j lim
  have last : stop-1<stop := by omega
  have terminal := holds _ last
  rw [(link _ last).1,Sparse.sat_bits,empty] at terminal
  obtain ⟨k,h,_⟩ := terminal
  exact List.not_mem_nil h

#print axioms refutation


end Census.BitRup.Lanes
