import P14DirectFour
import P14DirectTwo409

namespace Census.P14DirectFourModels
open P14DirectSlices P14DirectColumn P14DirectTransport TrivialMask TrivialPositive
open TrivialPositiveP14N29160
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
set_option Elab.async false

private theorem exhaust (xs ys : List Nat) (nd : xs.Nodup) (present : ∀ x ∈ xs, x ∈ ys)
    (upper : ys.length ≤ xs.length) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons a ys => simp at upper
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hit := present x (by simp)
    apply (List.perm_cons_erase hit).trans
    apply List.Perm.cons x
    apply ih (ys.erase x) tail
    · intro y hy
      apply (List.mem_erase_of_ne ?_).mpr (present y (by simp [hy]))
      intro equal
      exact fresh (equal ▸ hy)
    · rw [List.length_erase_of_mem hit]
      simp only [List.length_cons] at upper
      omega

def fiber (p : Problem) (need : Nat) := (rawMasks p).filter (below need)

private theorem fiber_length (p : Problem) (need : Nat) : (fiber p need).length = count p need := by
  simp [fiber,rawMasks,count,← List.countP_eq_length_filter,Function.comp_def]

attribute [local irreducible] count fullSolutions

/-- Pairs of accepted record index and the entire original option bit mask. -/
def records : List (Nat × Nat) := [
  (1,0x2000028000082000000840000000200824000010000000800000000000020000000800000000402000020000001000000000208),
  (2,0x2000028000082000000840000000200824000010000000800000000000020000000800000200402000020000000000000000048),
  (45,0x2002000088000000200000020008020824000000a0000000000000000002000000080000000000800a000000001000000000208),
  (46,0x2002000088000000200000020008020824000000a0000000000000000002000000080000020000800a000000000000000000048)]

def fourMasks := records.map Prod.snd

private theorem checked_records : records.all (fun x =>
    decide (x.1 < 29160 ∧ rowNumber columns x.1 p1_4.options.size = x.2) &&
      below (seed 3 409) x.2) = true := by decide +kernel

/-- The complete raw option masks of the original (3,409) branch, with
multiplicity inherited from fullSolutions and no prescribed selector order. -/
theorem four_masks : (fiber p1_4 (seed 3 409)).Perm fourMasks := by
  apply exhaust fourMasks _ (by decide +kernel)
  · intro m hm
    obtain ⟨pair,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hv,kept⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_records pair hi)
    obtain ⟨bound,bits⟩ := of_decide_eq_true hv
    have item : pair.2 ∈ listed p1_4 columns 29160 :=
      List.mem_map.mpr ⟨pair.1,List.mem_range.mpr bound,bits⟩
    exact List.mem_filter.mpr ⟨listed_positive accepted _ item,kept⟩
  · rw [fiber_length]
    exact P14DirectFour.upper

theorem exact_four : cell 3 409 = 4 := by
  simpa only [fiber_length,cell] using four_masks.length_eq

theorem partner_four : cell 3 412 = 4 :=
  (cell_swap 3 (by decide)).symm.trans exact_four

private theorem sums (t : Nat) : 584 + t + 2*4 = 592+t := by omega

theorem full_after_four : (fullSolutions p1_4).length =
    592 + (first.map (fun i => (unrestrictedColumns.map (cell i)).sum)).sum := by
  rw [P14DirectTwo409.full_after_zero_pair,exact_four]
  exact sums _

theorem upper_of_nine (matrix : ∀ i ∈ first, ∀ j ∈ unrestrictedColumns, cell i j ≤ proposed i j) :
    (fullSolutions p1_4).length ≤ 29160 :=
  P14DirectTwo409.upper_of_ten matrix (Nat.le_of_eq exact_four)

#print axioms four_masks
#print axioms exact_four
#print axioms partner_four
#print axioms full_after_four
#print axioms upper_of_nine
end Census.P14DirectFourModels
