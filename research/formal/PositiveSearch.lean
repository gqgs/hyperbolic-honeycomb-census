import Finite

/-! Proof-carrying pruning of the original ordered row-selection search.
Failure hints are checked on forced endpoint lanes of already selected
options. Missing or incorrect hints fall back to the original branches. -/
namespace Census.PositiveSearch

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Outside its domain a partial word must contribute zero to bitwise union. -/
def clean (p : Problem) : Bool := p.options.all fun a =>
  (List.range p.n).all fun x => a.domain.testBit x || slot a.value x == 0

private theorem clear {p : Problem} (h : clean p = true) {i : Nat} {a : Side}
    (ha : p.options[i]? = some a) {x : Nat} (hx : x < p.n) (hz : a.domain.testBit x = false) :
    slot a.value x = 0 := by
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp ha
  have hh := Array.all_eq_true.mp h i hi
  simpa [hz] using List.all_eq_true.mp hh x (List.mem_range.mpr hx)

private theorem slot_union (a b x : Nat) :
    slot (a ||| b) x = slot a x ||| slot b x := by
  unfold slot
  rw [Nat.shiftRight_or_distrib]
  exact Nat.or_mod_two_pow (n := 9)

private theorem fold_none (p : Problem) (l : List Nat) :
    l.foldl (place p) none = none := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

/-- A successful disjoint union retains every selected lane, including any
previously installed lane in the starting accumulator. -/
private theorem installed {p : Problem} (hc : clean p = true) (l : List Nat)
    (x : Nat) (hx : x < p.n) (d v D V : Nat)
    (zero : d.testBit x = false → slot v x = 0)
    (hf : l.foldl (place p) (some (d,v)) = some (D,V)) :
    (d.testBit x = true → slot V x = slot v x) ∧
    ∀ i ∈ l, ∀ a : Side, p.options[i]? = some a → a.domain.testBit x = true →
      slot V x = slot a.value x := by
  induction l generalizing d v with
  | nil =>
    simp at hf
    obtain ⟨rfl,rfl⟩ := hf
    simp
  | cons i l ih =>
    cases ha : p.options[i]? with
    | none => simp [place,ha,fold_none] at hf
    | some a =>
      by_cases hd : d &&& a.domain = 0
      · have hf' : l.foldl (place p) (some (d ||| a.domain,v ||| a.value)) = some (D,V) := by
          simpa [place,ha,hd] using hf
        have disj : (d.testBit x && a.domain.testBit x) = false := by
          simpa using congrArg (fun t : Nat => t.testBit x) hd
        have hzero (hz : (d ||| a.domain).testBit x = false) :
            slot (v ||| a.value) x = 0 := by
          simp only [Nat.testBit_or,Bool.or_eq_false_iff] at hz
          simp [slot_union,zero hz.1,clear hc ha hx hz.2]
        obtain ⟨keep,tail⟩ := ih _ _ hzero hf'
        constructor
        · intro h
          have za : a.domain.testBit x = false := by simpa [h] using disj
          simpa [slot_union,clear hc ha hx za] using keep (by simp [h])
        · intro j hj b hb bit
          rcases List.mem_cons.mp hj with hi | ht
          · subst j
            have e : a = b := Option.some.inj (ha.symm.trans hb)
            subst b
            have zd : d.testBit x = false := by simpa [bit] using disj
            simpa [slot_union,zero zd] using keep (by simp [bit])
          · exact tail j ht b hb bit
      · simp [place,ha,hd,fold_none] at hf

/-- The selected option predicts one actual lane at an in-range flag. -/
def prediction (p : Problem) (i x : Nat) : Option Nat := do
  let a ← p.options[i]?
  if x < p.n && a.domain.testBit x then some (slot a.value x) else none

private theorem prediction_sound {p : Problem} (hc : clean p = true) {out : List Nat}
    {e : Nat} (he : assembled p out = some e) {i x y : Nat} (hi : i ∈ out)
    (pred : prediction p i x = some y) : slot e x = y := by
  cases ha : p.options[i]? with
  | none => simp [prediction,ha] at pred
  | some a =>
    by_cases h : x < p.n ∧ a.domain.testBit x = true
    · simp [prediction,ha,h.1,h.2] at pred
      cases hz : out.foldl (place p) (some (0,0)) with
      | none => simp [assembled,hz] at he
      | some pair =>
        obtain ⟨d,v⟩ := pair
        by_cases hd : d = 2^p.n-1
        · simp [assembled,hz,hd] at he
          subst e
          exact ((installed hc out x h.1 0 0 d v (by simp [slot]) hz).2 i hi a ha h.2).trans pred
        · simp [assembled,hz,hd] at he
    · simp [prediction,ha,h] at pred

def forced (p : Problem) (x : Nat) : List Nat → Option Nat
  | [] => none
  | i::is => (prediction p i x).or (forced p x is)

private theorem forced_sound {p : Problem} {out : List Nat} {e x y : Nat}
    (hc : clean p = true) (he : assembled p out = some e) (ids : List Nat)
    (sub : ∀ i ∈ ids, i ∈ out) (h : forced p x ids = some y) : slot e x = y := by
  induction ids with
  | nil => contradiction
  | cons i is ih =>
    cases hp : prediction p i x with
    | none => exact ih (fun j hj => sub j (List.mem_cons_of_mem _ hj)) (by simpa [forced,hp] using h)
    | some z =>
      have hy : z = y := by simpa [forced,hp] using h
      exact (prediction_sound hc he (sub i (by simp)) hp).trans hy

def forcedWalk (p : Problem) (ids : List Nat) : Nat → Nat → Option Nat
  | 0, x => some x
  | n+1, x => do
    let y ← forced p x ids
    forcedWalk p ids n (slot p.s₁ y)

private theorem walk_sound {p : Problem} {out ids : List Nat} {e : Nat}
    (hc : clean p = true) (he : assembled p out = some e) (sub : ∀ i ∈ ids, i ∈ out)
    (n x y : Nat) (h : forcedWalk p ids n x = some y) : walk p e n x = y := by
  induction n generalizing x with
  | zero => simpa [forcedWalk,walk] using h
  | succ n ih =>
    cases hf : forced p x ids with
    | none => simp [forcedWalk,hf] at h
    | some z =>
      have eq := forced_sound hc he ids sub hf
      simpa [walk,step,eq] using ih (slot p.s₁ z) (by simpa [forcedWalk,hf] using h)

inductive Reason
  | clash (i j x : Nat)
  | polygon (x : Nat)

/-- The certificate can point to disagreeing chosen predictions at a flag,
or exhibit an incorrectly returning fully forced polygon walk. -/
def bad (p : Problem) (ids : List Nat) : Reason → Bool
  | .clash i j x =>
    ids.contains i && ids.contains j &&
      (prediction p i x).any fun y => (prediction p j x).any fun z => y != z
  | .polygon x =>
    decide (x < p.n) && (forcedWalk p ids (slot p.orders x) x).any fun y => y != x

private theorem bad_sound {p : Problem} (hc : clean p = true) {ids out : List Nat}
    (sub : ∀ i ∈ ids, i ∈ out) (r : Reason) (h : bad p ids r = true) :
    valid p out = false := by
  cases he : assembled p out with
  | none => simp [valid,he]
  | some e =>
    simp only [valid,he]
    apply Bool.eq_false_iff.mpr
    intro hv
    cases r with
    | clash i j x =>
      simp only [bad,Bool.and_eq_true,List.contains_iff_mem] at h
      cases hi : prediction p i x <;> cases hj : prediction p j x <;> simp_all [Option.any]
      rename_i y z
      exact h.2 ((prediction_sound hc he (sub i h.1.1) hi).symm.trans
        (prediction_sound hc he (sub j h.1.2) hj))
    | polygon x =>
      simp only [bad,Bool.and_eq_true,decide_eq_true_eq] at h
      cases hp : forcedWalk p ids (slot p.orders x) x with
      | none => simp [hp] at h
      | some y =>
        have ne : y ≠ x := by simpa [hp] using h.2
        have a := List.all_eq_true.mp hv x (List.mem_range.mpr h.1)
        simp only [Bool.and_eq_true,beq_iff_eq] at a
        exact ne ((walk_sound hc he sub _ _ _ hp).symm.trans a.2)

inductive Hints where
  | follow
  | reject (reason : Reason)
  | branch (children : List (Nat × Hints))
deriving Inhabited

private def Hints.refutes (p : Problem) (ids : List Nat) : Hints → Bool
  | .reject r => bad p ids r
  | _ => false

private def Hints.child (h : Hints) (i : Nat) : Hints :=
  match h with
  | .branch cs => ((cs.find? (fun c => c.1 == i)).map Prod.snd).getD .follow
  | _ => .follow

/-- A sound failure stops just that branch. A skipped row keeps the same
hint; all remaining rows branch on exactly the original ordered options. -/
def search (p : Problem) : List (List Nat) → List Nat → Hints → List (List Nat)
  | [], ids, h => if h.refutes p ids then [] else if valid p ids then [ids] else []
  | r::rs, ids, h => if h.refutes p ids then [] else
    if r.any (fun i => ids.contains i) then search p rs ids h
    else r.flatMap (fun i => search p rs (i::ids) (h.child i))

private theorem retains (rs : List (List Nat)) (ids out : List Nat)
    (mem : out ∈ selections rs ids) : ∀ i ∈ ids, i ∈ out := by
  induction rs generalizing ids with
  | nil =>
    have hz : out = ids := by simpa [selections] using mem
    subst ids
    exact fun _ h => h
  | cons r rs ih =>
    rw [selections] at mem
    split at mem
    · exact ih ids mem
    · obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp mem
      exact fun i hi => ih _ hm i (List.mem_cons_of_mem _ hi)

private theorem kills (p : Problem) (hc : clean p = true) (rs : List (List Nat))
    (ids : List Nat) (h : Hints) (hh : h.refutes p ids = true) :
    (selections rs ids).filter (valid p) = [] := by
  cases h with
  | follow | branch => contradiction
  | reject r =>
    apply List.filter_eq_nil_iff.mpr
    intro out hm hv
    have := bad_sound hc (retains rs ids out hm) r hh
    simp_all

/-- Equality is of lists, including order and multiplicity, regardless of
whether the untrusted hints are good, incomplete, or irrelevant. -/
theorem search_eq (p : Problem) (hc : clean p = true) (rs : List (List Nat))
    (ids : List Nat) (h : Hints) : search p rs ids h = (selections rs ids).filter (valid p) := by
  induction rs generalizing ids h with
  | nil =>
    cases hh : h.refutes p ids
    · cases hv : valid p ids <;> simp [search,hh,selections,hv,List.filter]
    · rw [search,if_pos hh,kills p hc _ _ _ hh]
  | cons r rs ih =>
    cases hh : h.refutes p ids
    · by_cases hit : r.any (fun i => ids.contains i) = true
      · simpa only [search,hh,Bool.false_eq_true,if_false,selections,if_pos hit] using ih ids h
      · simp only [search,hh,Bool.false_eq_true,if_false,selections,if_neg hit,List.filter_flatMap,ih]
    · rw [search,if_pos hh,kills p hc _ _ _ hh]

theorem selections_append (first tail : List (List Nat)) (ids : List Nat) :
    selections (first ++ tail) ids = (selections first ids).flatMap (selections tail) := by
  induction first generalizing ids with
  | nil => simp [selections]
  | cons r rs ih =>
    rw [List.cons_append,selections,selections]
    split
    · apply ih
    · simp [ih,List.flatMap_assoc]

/-- A checked contradiction excludes even a larger selection whose row
order differs from the core witness. -/
theorem installed_lane {p : Problem} (hc : clean p = true) {out : List Nat}
    {e i x : Nat} (he : assembled p out = some e) (hi : i ∈ out) (hx : x < p.n)
    {a : Side} (ha : p.options[i]? = some a) (bit : a.domain.testBit x = true) :
    slot e x = slot a.value x := prediction_sound hc he hi (by simp [prediction,ha,hx,bit])

theorem illegal_superset {p : Problem} (hc : clean p = true) {ids out : List Nat}
    (sub : ∀ i ∈ ids, i ∈ out) (r : Reason) (h : bad p ids r = true) :
    valid p out = false := bad_sound hc sub r h

theorem contains_prefix {rows : List (List Nat)} {ids out : List Nat}
    (h : out ∈ selections rows ids) : ∀ i ∈ ids, i ∈ out := retains rows ids out h

#print axioms search_eq
end Census.PositiveSearch
