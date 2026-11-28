import TrivialPositivePlanes
import TrivialMaskBounds

namespace Census.TrivialPositive
open TrivialMask

def listed (p : Problem) (c : Columns) (width : Nat) : List Nat :=
  (List.range width).map fun j => rowNumber c j p.options.size

def climb (c : Columns) (start : Nat) : Nat → Nat → Nat
  | 0, v => v
  | n+1, v =>
    let a := c (start+n)
    let b := a >>> 1
    let d := a ^^^ b
    let old := climb c start n v
    (b &&& d) ||| (old ^^^ (old &&& d))

theorem climb_eq (c : Columns) (s n : Nat) :
    climb c s n (ascending c s) = ascending c (s+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [climb,ascending,ih]
    rfl

theorem listed_nodup {p : Problem} {c : Columns} {width : Nat}
    (sorted : ascending c p.options.size = 2^(width-1)-1) : (listed p c width).Nodup := by
  have adj (j : Nat) (hj : j+1 < width) :
      rowNumber c j p.options.size < rowNumber c (j+1) p.options.size := by
    apply of_decide_eq_true
    rw [← ascending_bit,sorted,Nat.testBit_two_pow_sub_one]
    simp; omega
  have strict (j k : Nat) (hjk : j < k) (hk : k < width) :
      rowNumber c j p.options.size < rowNumber c k p.options.size := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : j = k
      · simpa [h] using adj k hk
      · exact Nat.lt_trans (ih (by omega) (by omega)) (adj k hk)
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem
    (fun _ hb h => Nat.ne_of_lt (strict _ _ h (List.mem_range.mp hb))) List.pairwise_lt_range

theorem listed_positive {p : Problem} {c : Columns} {width : Nat}
    (accepted : ∀ j < width, ∃ out ∈ fullSolutions p, (ids p c j).Perm out) :
    ∀ m ∈ listed p c width, m ∈ rawMasks p := by
  intro m hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  obtain ⟨out,ho,perm⟩ := accepted j (List.mem_range.mp hj)
  exact List.mem_map.mpr ⟨out,ho,((row_mask p c j).trans (mask_perm perm)).symm⟩

private theorem length_le (a b : List Nat) (nd : a.Nodup) (sub : ∀ x ∈ a, x ∈ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have h : xs.length ≤ (b.erase x).length := ih _ tail fun y hy =>
      (List.mem_erase_of_ne (by intro eq; subst y; contradiction)).mpr
        (sub y (by simp [hy]))
    rw [List.length_erase_of_mem hx] at h
    have pos : b.length > 0 := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem lower_bound {p : Problem} {c : Columns} {width : Nat}
    (sorted : ascending c p.options.size = 2^(width-1)-1)
    (accepted : ∀ j < width, ∃ out ∈ fullSolutions p, (ids p c j).Perm out) :
    width ≤ (fullSolutions p).length := by
  simpa [listed,rawMasks] using length_le (listed p c width) (rawMasks p)
    (listed_nodup sorted) (listed_positive accepted)

#print axioms lower_bound
end Census.TrivialPositive
