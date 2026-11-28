import TrivialMaskUnordered
import PositiveCores

namespace Census.TrivialMask

def Subproblem (p : Problem) (m : Nat) (ids : List Nat) : Prop :=
  ids ∈ fullSolutions p ∧ below m (mask ids) = true

def Impossible (p : Problem) (m : Nat) : Prop :=
  ∀ ids, ¬ Subproblem p m ids

def Forces (p : Problem) (m extra : Nat) : Prop :=
  ∀ ids, Subproblem p m ids → below extra (mask ids) = true

private theorem below_or (a b x : Nat) :
    below (a ||| b) x = (below a x && below b x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,below_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by simp [hi]),fun i hi => h i (by simp [hi])⟩
  · rintro ⟨ha,hb⟩ i hi
    rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using hi) with a | b
    · exact ha i a
    · exact hb i b

theorem zero_of (p : Problem) (m : Nat) (no : Impossible p m) : count p m = 0 := by
  apply List.countP_eq_zero.mpr
  exact fun ids hin h => no ids ⟨hin,h⟩

theorem force_count (p : Problem) (m extra : Nat) (forced : Forces p m extra) :
    count p m = count p (m ||| extra) := by
  apply List.countP_congr
  intro ids hin
  simp only [below_or,Bool.and_eq_true]
  exact ⟨fun h => ⟨h,forced _ ⟨hin,h⟩⟩,And.left⟩

/-- A certified absent child can be omitted entirely from the branch tape.
The computational cost of testing an omitted child is one rule check. -/
theorem split_pruned (p : Problem) (good : Good p) (m : Nat) (r : List Nat)
    (row : r ∈ p.rows) (skip : Nat → Bool)
    (safe : ∀ i ∈ r, skip i = true → Impossible p (2^i ||| m)) :
    count p m = ((r.filter (fun i => !skip i)).map (fun i => count p (2^i ||| m))).sum := by
  rw [split_count p good m r row]
  clear row
  induction r with
  | nil => rfl
  | cons i r ih =>
    have tail := ih (fun j hj => safe j (by simp [hj]))
    cases h : skip i
    · simp [h,tail]
    · have zero := zero_of _ _ (safe i (by simp) h)
      simp [h,zero,tail]

/-- Existing checked polygon/clash cores can certify any mask extension. -/
theorem forbidden {p : Problem} {m bad : Nat} (core : PositiveSearch.Forbidden p bad)
    (subset : below bad m = true) : Impossible p m := by
  intro ids hs
  have enough : below bad (mask ids) = true := (below_iff _ _).mpr
    fun i hi => (below_iff _ _).mp hs.2 i ((below_iff _ _).mp subset i hi)
  have fail := core ids (by simpa [below] using enough)
  have pass := (List.mem_filter.mp hs.1).2
  simp [pass] at fail

/-- The implementation can choose a compact table of consequences.
Each successful rule application must supply its semantic certificate. -/
structure Rules (p : Problem) where
  reject : Nat → Nat → Bool
  imply : Nat → Nat → Nat → Bool
  reject_sound : ∀ m h, reject m h = true → Impossible p m
  imply_sound : ∀ m extra h, imply m extra h = true → Forces p m extra

inductive Op where
  | split (row firstChild : Nat)
  | splitPruned (row hints firstChild : Nat)
  | done
  | accept (ids : List Nat)
  | reject (hint : Nat)
  | force (extra hint next : Nat)
deriving Inhabited

/-- Success sums the returns from the consecutive children of a row.
Missing or malformed instructions return none and supply no count. -/
def sumChildren (f : Nat → Nat → Option Nat) : List Nat → Nat → Option Nat
  | [], _ => some 0
  | i::r, start => do
    let n ← f i start
    let s ← sumChildren f r (start+1)
    return n+s

private theorem sumChildren_sound {f : Nat → Nat → Option Nat} {value : Nat → Nat}
    (r : List Nat) (start n : Nat) (run : sumChildren f r start = some n)
    (correct : ∀ i ∈ r, ∀ pos v, f i pos = some v → value i = v) :
    (r.map value).sum = n := by
  induction r generalizing start n with
  | nil => simpa [sumChildren] using run
  | cons i r ih =>
    cases h : f i start with
    | none => simp [sumChildren,h] at run
    | some v =>
      cases hs : sumChildren f r (start+1) with
      | none => simp [sumChildren,h,hs] at run
      | some s =>
        have ev := correct i (by simp) start v h
        have et := ih _ _ hs (fun j hj => correct j (by simp [hj]))
        simpa [sumChildren,h,hs,ev,et] using run

def run (p : Problem) (rules : Rules p) (tape : Array Op) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, pos, m => do
    match ← tape[pos]? with
    | .accept ids => if acceptOrder p m ids then some 1 else none
    | .done => if rowOK p m then some (leaf p m) else none
    | .reject hint => if rules.reject m hint then some 0 else none
    | .force extra hint next =>
      if rules.imply m extra hint then run p rules tape fuel next (m ||| extra) else none
    | .splitPruned j hints start =>
      let r ← p.rows[j]?
      let use := r.filter (fun i => !rules.reject (2^i ||| m) (hints+i))
      sumChildren (fun i child => run p rules tape fuel child (2^i ||| m)) use start
    | .split j start =>
      let r ← p.rows[j]?
      sumChildren (fun i child => run p rules tape fuel child (2^i ||| m)) r start

theorem run_sound (p : Problem) (good : Good p) (rules : Rules p) (tape : Array Op)
    (fuel pos m n : Nat) (h : run p rules tape fuel pos m = some n) :
    count p m = n := by
  induction fuel generalizing pos m n with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases hc : tape[pos]? with
    | none => simp [run,hc] at h
    | some op =>
      cases op with
      | accept ids =>
        cases ok : acceptOrder p m ids <;> simp [run,hc,ok] at h
        exact (count_one_of_accept good ok).trans h
      | done =>
        cases ok : rowOK p m <;> simp [run,hc,ok] at h
        exact (terminal p good m ok).trans h
      | reject k =>
        cases ok : rules.reject m k <;> simp [run,hc,ok] at h
        exact (zero_of p m (rules.reject_sound m k ok)).trans h
      | force extra hint next =>
        cases ok : rules.imply m extra hint <;> simp [run,hc,ok] at h
        exact (force_count p m extra (rules.imply_sound _ _ _ ok)).trans (ih _ _ _ h)
      | splitPruned j hints start =>
        cases hr : p.rows[j]? with
        | none => simp [run,hc,hr] at h
        | some r =>
          rw [split_pruned p good m r (List.mem_of_getElem? hr)
            (fun i => rules.reject (2^i ||| m) (hints+i))
            (fun i _ => rules.reject_sound _ _)]
          apply sumChildren_sound _ start n (by simpa [run,hc,hr] using h)
          exact fun _ _ _ _ child => ih _ _ _ child
      | split j start =>
        cases hr : p.rows[j]? with
        | none => simp [run,hc,hr] at h
        | some r =>
          rw [split_count p good m r (List.mem_of_getElem? hr)]
          apply sumChildren_sound r start n (by simpa [run,hc,hr] using h)
          exact fun _ _ _ _ child => ih _ _ _ child

theorem certified_length (p : Problem) (good : Good p) (rules : Rules p) (tape : Array Op)
    (fuel n : Nat) (checked : run p rules tape fuel 0 0 = some n) :
    (fullSolutions p).length = n := (root p).symm.trans (run_sound p good rules tape _ _ _ _ checked)

#print axioms certified_length
end Census.TrivialMask
