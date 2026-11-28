import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Census

/-- A partial endpoint involution. The domain is a flag bitset; nine bits
per flag encode the endpoint. There are at most 336 flags in this family. -/
structure Side where
  domain : Nat
  value : Nat
deriving Inhabited

structure Problem where
  n : Nat
  s₁ : Nat
  s₂ : Nat
  s₃ : Nat
  tags : Nat
  orders : Nat
  signs : Nat
  rootReverses : Bool
  options : Array Side
  /-- One row per edge orbit. Each row lists exactly its incident options. -/
  rows : List (List Nat)
deriving Inhabited

def slot (v i : Nat) : Nat := (v >>> (9*i)) % 512

def step (p : Problem) (e x : Nat) : Nat := slot p.s₁ (slot e x)

def walk (p : Problem) (e : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => walk p e n (step p e x)

/-- Checks the required rank moves on all flag orbits. -/
def validEnd (p : Problem) (e : Nat) : Bool :=
  (List.range p.n).all fun x =>
    let y := slot e x
    y < p.n && slot e y == x && slot p.tags x == slot p.tags y &&
    slot e (slot p.s₂ x) == slot p.s₂ y &&
    slot e (slot p.s₃ x) == slot p.s₃ y &&
    walk p e (slot p.orders x) x == x

def place (p : Problem) (data : Option (Nat × Nat)) (i : Nat) : Option (Nat × Nat) := do
  let (d,e) ← data
  let a ← p.options[i]?
  if (d &&& a.domain) != 0 then none else some (d ||| a.domain,e ||| a.value)

def assembled (p : Problem) (ids : List Nat) : Option Nat := do
  let (d,e) ← ids.foldl (place p) (some (0,0))
  if d == 2^p.n-1 then some e else none

def valid (p : Problem) (ids : List Nat) : Bool :=
  match assembled p ids with
  | some e => validEnd p e
  | none => false

def markedChiral (p : Problem) (e : Nat) : Bool :=
  !p.rootReverses && (List.range p.n).all (fun x => p.signs.testBit x != p.signs.testBit (slot e x))

/-- Enumerate a compatible choice for each edge orbit in order. An option
can cover two rows, in which case its second occurrence is forced. -/
def selections (rows : List (List Nat)) (selected : List Nat) : List (List Nat) :=
  match rows with
  | [] => [selected]
  | row :: rs =>
    if row.any (fun i => selected.contains i) then selections rs selected
    else row.flatMap (fun i => selections rs (i :: selected))

def fullSolutions (p : Problem) : List (List Nat) :=
  (selections p.rows []).filter (valid p)

/-- Every feasible exact cover occurs on this search tree. This proof only
uses that each row is met, and follows a target cover at each branch. -/
theorem extendSelection (rows : List (List Nat)) (current target : List Nat)
    (within : ∀ i ∈ current, i ∈ target)
    (hit : ∀ r ∈ rows, ∃ i ∈ r, i ∈ target) :
    ∃ out ∈ selections rows current,
      (∀ i ∈ out, i ∈ target) ∧ (∀ i ∈ current, i ∈ out) ∧
      (∀ r ∈ rows, ∃ i ∈ r, i ∈ out) := by
  induction rows generalizing current with
  | nil => exact ⟨current, by simp [selections], within, by simp, by simp⟩
  | cons r rs ih =>
    have tailHit : ∀ s ∈ rs, ∃ i ∈ s, i ∈ target :=
      fun s hs => hit s (List.mem_cons_of_mem _ hs)
    unfold selections
    split
    next h =>
      obtain ⟨out,ho,sub,keep,rest⟩ := ih current within tailHit
      refine ⟨out,ho,sub,keep,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with hs | hs
      · subst s
        obtain ⟨i,hi,hc⟩ := List.any_eq_true.mp h
        exact ⟨i,hi,keep i (by simpa using hc)⟩
      · exact rest s hs
    next =>
      obtain ⟨i,hi,ht⟩ := hit r (by simp)
      have sub' : ∀ j ∈ i :: current, j ∈ target := by
        intro j hj
        rcases List.mem_cons.mp hj with h | h
        · simpa [h] using ht
        · exact within j h
      obtain ⟨out,ho,sub,keep,rest⟩ := ih (i::current) sub' tailHit
      refine ⟨out,List.mem_flatMap.mpr ⟨i,hi,ho⟩,sub,?_,?_⟩
      · exact fun j hj => keep j (List.mem_cons_of_mem _ hj)
      · intro s hs
        rcases List.mem_cons.mp hs with h | h
        · subst s; exact ⟨i,hi,keep i (by simp)⟩
        · exact rest s h


/-- An exact cover is recovered as a set, including self-pairings. -/
theorem selectionExhaustive (rows : List (List Nat)) (target : List Nat)
    (hit : ∀ r ∈ rows, ∃ i ∈ r, i ∈ target)
    (unique : ∀ r ∈ rows, ∀ i ∈ r, i ∈ target → ∀ j ∈ r, j ∈ target → i = j)
    (used : ∀ i ∈ target, ∃ r ∈ rows, i ∈ r) :
    ∃ out ∈ selections rows [], ∀ i, i ∈ out ↔ i ∈ target := by
  obtain ⟨out,ho,sub,_,cover⟩ := extendSelection rows [] target (by simp) hit
  refine ⟨out,ho,fun i => ⟨sub i,?_⟩⟩
  intro hi
  obtain ⟨r,hr,hir⟩ := used i hi
  obtain ⟨j,hjr,hjo⟩ := cover r hr
  rw [unique r hr i hir hi j hjr (sub j hjo)]
  exact hjo

end Census
