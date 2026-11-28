import P14Direct2x409Src32768
import P14DirectColumn

namespace Census.P14DirectTwo409
open P14DirectSlices P14DirectColumn P14DirectTransport TrivialMask
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false

private theorem singleton_test (m i : Nat) : below (2^i) m = m.testBit i := by
  simpa [below] using below_add 0 m i

private theorem count_pair (p : Problem) (i j : Nat) :
    0 < count p (seed i j) ↔ ∃ ids ∈ fullSolutions p, i ∈ ids ∧ j ∈ ids := by
  simp only [count,List.countP_pos_iff,seed,below_add,singleton_test,Bool.and_eq_true,
    bit_mask,decide_eq_true_eq]

attribute [local irreducible] count fullSolutions

theorem cell2_409 : cell 2 409 = 0 :=
  Nat.le_zero.mp P14Direct2x409Src32768.upper

theorem cell2_412 : cell 2 412 = 0 :=
  (cell_swap 2 (by decide)).symm.trans cell2_409

/-- The two marked choices for chart 2 both vanish; only one of the
original matrix terms outside columns 410, 411 and 413 remains. -/
theorem full_after_zero_pair : (fullSolutions p1_4).length =
    584 + (first.map (fun i => (unrestrictedColumns.map (cell i)).sum)).sum +
      2 * cell 3 409 := by
  rw [full_after_column,cell2_409,Nat.zero_add]

theorem upper_of_ten (matrix : ∀ i ∈ first, ∀ j ∈ unrestrictedColumns, cell i j ≤ proposed i j)
    (four : cell 3 409 ≤ 4) : (fullSolutions p1_4).length ≤ 29160 := by
  apply upper_of_eleven
  intro i hi j hj distinct
  change j ∈ 409 :: unrestrictedColumns at hj
  rcases List.mem_cons.mp hj with rfl | tail
  · simp only [first,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact (distinct rfl).elim
    · rw [cell2_409]; exact Nat.zero_le _
    · exact four
  · exact matrix i hi j tail

def firstRow : List Nat := [0,1,2,3]

/-- Concrete addresses in the previously checked, unquotiented witness table. -/
private def representative : Nat → Nat → Nat
  | 1,409 => 0 | 1,410 => 424 | 1,411 => 5816 | 1,412 => 25132 | 1,413 => 25428
  | 2,410 => 296 | 2,411 => 6160 | 2,413 => 25716
  | 3,409 => 1 | 3,410 => 617 | 3,411 => 5819 | 3,412 => 25145 | 3,413 => 25708
  | _,_ => 0

private def supported (i j : Nat) : Bool :=
  let k := representative i j
  decide (i < p1_4.options.size ∧ j < p1_4.options.size ∧ k < 29160) &&
    (TrivialPositive.chosen TrivialPositiveP14N29160.columns k i &&
     TrivialPositive.chosen TrivialPositiveP14N29160.columns k j)

private theorem witnessed : firstRow.all (fun i => second.all (fun j =>
    if proposed i j = 0 then true else supported i j)) = true := by decide +kernel

private theorem empty_cases : firstRow.all (fun i => second.all (fun j => decide
    (proposed i j = 0 → i = 0 ∨ j = 408 ∨ (i = 2 ∧ (j = 409 ∨ j = 412))))) = true :=
  by decide +kernel

theorem actual_rows :
    p1_4.rows[0]? = some firstRow ∧ p1_4.rows[29]? = some second := by decide +kernel

/-- Exact support of all 24 pairs from the first and last mandatory rows.
The numbers in the proposed matrix are used here only for their zero pattern. -/
theorem matrix_support (i j : Nat) (hi : i ∈ firstRow) (hj : j ∈ second) :
    (∃ ids ∈ fullSolutions p1_4, i ∈ ids ∧ j ∈ ids) ↔ proposed i j ≠ 0 := by
  constructor
  · rintro ⟨ids,real,hitI,hitJ⟩ none
    have no := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp empty_cases i hi) j hj)
    have positive : 0 < cell i j := (count_pair p1_4 i j).mpr ⟨ids,real,hitI,hitJ⟩
    rcases no none with rfl | rfl | ⟨rfl,rfl | rfl⟩
    · exact P14RootZero.excludes real hitI
    · rw [column408] at positive; exact Nat.lt_irrefl _ positive
    · rw [cell2_409] at positive; exact Nat.lt_irrefl _ positive
    · rw [cell2_412] at positive; exact Nat.lt_irrefl _ positive
  · intro nonempty
    have lookup := List.all_eq_true.mp (List.all_eq_true.mp witnessed i hi) j hj
    simp only [if_neg nonempty,supported,Bool.and_eq_true,decide_eq_true_eq] at lookup
    obtain ⟨⟨boundI,boundJ,boundRecord⟩,bitI,bitJ⟩ := lookup
    obtain ⟨ids,real,perm⟩ := TrivialPositiveP14N29160.accepted (representative i j) boundRecord
    exact ⟨ids,real,perm.mem_iff.mp (List.mem_filter.mpr ⟨List.mem_range.mpr boundI,bitI⟩),
      perm.mem_iff.mp (List.mem_filter.mpr ⟨List.mem_range.mpr boundJ,bitJ⟩)⟩

theorem count_support (i j : Nat) (hi : i ∈ firstRow) (hj : j ∈ second) :
    0 < cell i j ↔ proposed i j ≠ 0 :=
  (count_pair p1_4 i j).trans (matrix_support i j hi hj)

#print axioms cell2_409
#print axioms cell2_412
#print axioms matrix_support
#print axioms count_support
#print axioms full_after_zero_pair
#print axioms upper_of_ten
end Census.P14DirectTwo409
