import TrivialPositiveOrder

namespace Census.TrivialPositive
open TrivialMask

/-- An accepted column lane belongs to the branch precisely when all seed charts occur. -/
def laneWord (c : Columns) (width : Nat) : List Nat → Nat
  | [] => 2^width-1
  | i::is => c i &&& laneWord c width is

theorem laneWord_bit (c : Columns) (width j : Nat) (hj : j < width) (seed : List Nat) :
    (laneWord c width seed).testBit j = true ↔ ∀ i ∈ seed, chosen c j i = true := by
  induction seed with
  | nil => simp [laneWord,hj]
  | cons i is ih => simp [laneWord,ih,chosen,col]

private theorem nodup_length_le {a b : List Nat} (nd : a.Nodup) (sub : ∀ x ∈ a, x ∈ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have h := ih (b:=b.erase x) tail fun y hy =>
      (List.mem_erase_of_ne (by intro eq; subst y; contradiction)).mpr (sub y (by simp [hy]))
    rw [List.length_erase_of_mem hx] at h
    have pos := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- The branch of the original marked-selector list contains all distinct accepted lanes
whose packed bit survives the column intersection. -/
theorem branch_lower {p : Problem} {c : Columns} {width : Nat} (seed : List Nat)
    (bounded : ∀ i ∈ seed, i < p.options.size)
    (sorted : ascending c p.options.size = 2^(width-1)-1)
    (accepted : ∀ j < width, ∃ out ∈ fullSolutions p, (ids p c j).Perm out) :
    (List.range width).countP (laneWord c width seed).testBit ≤ count p (mask seed) := by
  have eq (j : Nat) (hj : j ∈ List.range width) :
      (laneWord c width seed).testBit j = below (mask seed) (rowNumber c j p.options.size) := by
    apply Bool.eq_iff_iff.mpr
    rw [laneWord_bit _ _ _ (List.mem_range.mp hj),below_iff]
    simp only [bit_mask,decide_eq_true_eq,rowBits,Bool.and_eq_true]
    exact ⟨fun h i hi => ⟨bounded i hi,h i hi⟩,fun h i hi => (h i hi).2⟩
  let keep := below (mask seed)
  have sub : ∀ x ∈ (listed p c width).filter keep, x ∈ (rawMasks p).filter keep := by
    intro x hx
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨listed_positive accepted x ha,hb⟩
  have bound := nodup_length_le ((listed_nodup sorted).sublist List.filter_sublist) sub
  simp only [←List.countP_eq_length_filter,listed,rawMasks,List.countP_map] at bound
  calc
    _ = (List.range width).countP (fun j => below (mask seed) (rowNumber c j p.options.size)) :=
      List.countP_congr fun j hj => by rw [eq j hj]
    _ ≤ _ := bound

/-- A divide-and-conquer population count with a uniform-lane shortcut. Depth only
changes evaluation cost. The result counts the indicated low bits for every word. -/
def packedCount : Nat → Nat → Nat → Nat
  | 0, width, word => (List.range width).countP word.testBit
  | depth+1, width, word =>
    if word = 0 then 0 else if word = 2^width-1 then width else
    let half := width/2
    packedCount depth half (word % 2^half) +
      packedCount depth (width-half) (word >>> half)

theorem packedCount_eq (depth width word : Nat) :
    packedCount depth width word = (List.range width).countP word.testBit := by
  induction depth generalizing width word with
  | zero => rfl
  | succ depth ih =>
    rw [packedCount]
    split
    · subst word
      symm
      apply List.countP_eq_zero.mpr
      intro i _
      simp
    split
    · subst word
      rw [List.countP_eq_length_filter]
      have all : (List.range width).filter (2^width-1).testBit = List.range width :=
        List.filter_eq_self.mpr fun i hi => by simpa using List.mem_range.mp hi
      rw [all,List.length_range]
    · simp only [ih]
      let h := width/2
      change (List.range h).countP (word % 2^h).testBit +
        (List.range (width-h)).countP (word >>> h).testBit = _
      have le : h ≤ width := Nat.div_le_self _ _
      conv => rhs; rw [←Nat.add_sub_of_le le,List.range_add,List.countP_append,List.countP_map]
      congr 1
      · apply List.countP_congr
        intro j hj
        simp [List.mem_range.mp hj]
      · apply List.countP_congr
        intro j _
        simp

theorem packed_branch_lower {p : Problem} {c : Columns} {width : Nat} (depth : Nat)
    (seed : List Nat) (bounded : ∀ i ∈ seed, i < p.options.size)
    (sorted : ascending c p.options.size = 2^(width-1)-1)
    (accepted : ∀ j < width, ∃ out ∈ fullSolutions p, (ids p c j).Perm out) :
    packedCount depth width (laneWord c width seed) ≤ count p (mask seed) := by
  rw [packedCount_eq]
  exact branch_lower seed bounded sorted accepted

#print axioms packed_branch_lower
end Census.TrivialPositive
