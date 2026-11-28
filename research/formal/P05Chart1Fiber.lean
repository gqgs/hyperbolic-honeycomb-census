import FiberComplement
import trivial_search_p0_5
import TrivialMaskTables

namespace Census.P05Chart1.Fiber
open TrivialMask BitRup FiberComplement TrivialCompact TrivialChain.p0_5
set_option Elab.async false

private theorem falsified {ids xs : List Nat} (sub : below (mask xs) (mask ids)=true) :
    ¬ Sat (mask ids).testBit (negative xs) := by
  rintro ⟨k,bit,lit⟩
  have mem : k ∈ xs.map (2 * ·) := by simpa only [negative,bit_mask,decide_eq_true_eq] using bit
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
  have hit := (below_iff _ _).mp sub i (by simpa only [bit_mask,decide_eq_true_eq] using inside)
  simp [Lit,hit] at lit

/-- Input IDs refer to the original polygon/overlap/row tests or the proposed
complete-row keys. Every signed literal uses 11 bits for the 528 chart options. -/
def sourceTest (keys : Nat → List Nat) (size : Nat) (row : Nat → Nat)
    (raw : Nat → List Nat) (hint : Nat → Hint) (i : Nat) : Bool :=
  decide (row i=mask (raw i)) && check p0_5 index (fun t => mask (keys t)) size (raw i) (hint i)

/-- A single localized upper certificate. The rows, semantic source and RUP
references are all checked against the original selector. Key validity and
ordering are unnecessary. -/
theorem upper (seed : List Nat) (size : Nat) (keys : Nat → List Nat)
    (rows : List Nat) (rowsEq : rows=p0_5.rows.map mask)
    (hits : ∀ i<size, DirectTreeUpper.hits rows (mask (keys i))=true)
    (row : Nat → Nat) (raw : Nat → List Nat) (hint : Nat → Hint) (first final : Nat)
    (sources : ∀ i < first, sourceTest keys size row raw hint i=true)
    (derived : ∀ i, first≤i → i≤final → ∃ s, BitRup.pass row 11 i s=true)
    (negativeSeed : row final=negative seed) : count p0_5 (mask seed)≤size := by
  apply FiberComplement.bound good_p0_5 (mask seed) size keys rows rowsEq hits
  intro ids branch outside
  have ban : Outside (fun i => mask (keys i)) size ids :=
    fun i hi sub => falsified sub (outside i hi)
  have trusted (i : Nat) (hi : i<first) : Sat (mask ids).testBit (row i) := by
    obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp (sources i hi)
    rw [of_decide_eq_true eq,FiberComplement.bits_eq (raw i),Sparse.sat_bits]
    exact clause_sound _ cleanOptions good_p0_5 index indexed _ _ _ branch.1 ban _ _ ok
  have known (i : Nat) (stop : i≤final) : Sat (mask ids).testBit (row i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases start : i<first
      · exact trusted i start
      obtain ⟨s,hs⟩ := derived i (Nat.le_of_not_lt start) stop
      exact BitRup.learned _ row 11 i s hs (fun j hj => ih j hj (Nat.le_trans (Nat.le_of_lt hj) stop))
  exact falsified branch.2 (negativeSeed ▸ known final (Nat.le_refl _))

#print axioms upper
end Census.P05Chart1.Fiber
