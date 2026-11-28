import TrivialMaskReplay

/-! An upper bound from any finite family of determining coordinates.
An admissible coordinate tuple is counted once even when several rows have the
same chart. All cardinalities count the original list of marked selectors. -/
namespace Census.TrivialRectangle
open TrivialMask

def possible (p : Problem) (seed : Nat) :=
  ((fullSolutions p).map mask).filter (below seed)

theorem possible_length (p : Problem) (seed : Nat) :
    (possible p seed).length = count p seed := by
  rw [possible,←List.countP_eq_length_filter,List.countP_map]
  rfl

theorem possible_mem {p : Problem} {seed m : Nat} :
    m ∈ possible p seed ↔ ∃ ids, Subproblem p seed ids ∧ mask ids=m := by
  constructor
  · intro hm
    obtain ⟨hm,sub⟩ := List.mem_filter.mp hm
    obtain ⟨ids,hs,rfl⟩ := List.mem_map.mp hm
    exact ⟨ids,⟨hs,sub⟩,rfl⟩
  · rintro ⟨ids,hs,rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ids,hs.1,rfl⟩,hs.2⟩

private theorem length_le {α : Type} [DecidableEq α] (s t : List α) (nd : s.Nodup)
    (within : ∀ i∈s, i∈t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    have head := List.nodup_cons.mp nd
    have atT := within a (by simp)
    have small := ih (t.erase a) head.2 (fun i hi =>
      (List.mem_erase_of_ne (show i ≠ a from fun q => head.1 (q ▸ hi))).mpr (within i (by simp [hi])))
    have pos := List.length_pos_of_mem atT
    rw [List.length_erase_of_mem atT] at small
    simp only [List.length_cons]
    omega

/-- An exact upper bound also follows from a list containing the whole residual.
The list may contain repeated or invalid candidates. -/
theorem cover_bound {p : Problem} (good : Good p) (seed : Nat) (candidates : List Nat)
    (within : ∀ ids, Subproblem p seed ids → mask ids ∈ candidates) :
    count p seed ≤ candidates.length := by
  rw [←possible_length]
  apply length_le _ _ ((masks_nodup p good).filter _)
  intro m real
  obtain ⟨ids,hs,rfl⟩ := possible_mem.mp real
  exact within ids hs

def coordinates : List (List Nat) → List (List Nat)
  | [] => [[]]
  | r::rs => r.flatMap fun x => (coordinates rs).map (x::·)

def capacity : List (List Nat) → Nat
  | [] => 1
  | r::rs => r.length * capacity rs

theorem coordinates_length (rows : List (List Nat)) :
    (coordinates rows).length = capacity rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp [coordinates,capacity,List.length_flatMap,List.map_const',ih]

/-- Bounds any real residual by the product of proposed coordinate domain sizes.
Completeness needs a code for every real selector and injectivity only on this
specific residual. A key may contain fewer coordinates than the original rows. -/
theorem bound {p : Problem} (good : Good p) (seed : Nat) (domains : List (List Nat))
    (code : Nat → List Nat)
    (lands : ∀ m∈possible p seed, code m ∈ coordinates domains)
    (determines : ∀ a∈possible p seed, ∀ b∈possible p seed, code a=code b → a=b) :
    count p seed ≤ capacity domains := by
  have nd : (possible p seed).Nodup := (masks_nodup p good).filter _
  have unique : ((possible p seed).map code).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem fun ha hb neq equal => neq (determines _ ha _ hb equal))
  have enough := length_le _ (coordinates domains) unique (fun v hv => by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
    exact lands m hm)
  simpa [coordinates_length,possible_length] using enough

#print axioms cover_bound
#print axioms bound
end Census.TrivialRectangle
