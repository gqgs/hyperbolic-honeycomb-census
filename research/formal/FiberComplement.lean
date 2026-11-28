import DirectTreeUpper
import BitRupLanes
import trivial_search_compact

namespace Census.FiberComplement
open TrivialMask BitRup BitRup.Sparse TrivialRectangle

def negative (xs : List Nat) : Nat := mask (xs.map (2 * ·))

theorem negative_holds {xs : List Nat} {a : Nat → Bool}
    (k : Nat) (hk : k ∈ xs) (off : a k = false) : Sat a (negative xs) := by
  refine ⟨2*k, ?_, ?_⟩
  · simp only [negative,bit_mask,decide_eq_true_eq,List.mem_map]
    exact ⟨k,hk,rfl⟩
  · simp [Lit,off]

private theorem meets {p : Problem} {rows : List Nat} (hr : rows=p.rows.map mask)
    {m : Nat} (h : DirectTreeUpper.hits rows m = true) :
    ∀ r ∈ p.rows, ∃ i ∈ r, m.testBit i=true := by
  intro r mem
  have nz := bne_iff_ne.mp (List.all_eq_true.mp h (mask r) (hr ▸ List.mem_map_of_mem mem))
  apply Classical.byContradiction
  intro none
  apply nz
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i ∈ r
  · have off : m.testBit i = false := by
      cases t : m.testBit i with
      | true => exact (none ⟨i,hi,t⟩).elim
      | false => rfl
    simp [Nat.testBit_and,bit_mask,hi,off]
  · simp [Nat.testBit_and,bit_mask,hi]

/-- The proposed candidates need only meet all compulsory rows. A refutation
of their joint complement proves the upper bound, including raw multiplicity. -/
theorem bound {p : Problem} (good : Good p) (seed n : Nat) (keys : Nat → List Nat)
    (rows : List Nat) (rowEq : rows=p.rows.map mask)
    (complete : ∀ i < n, DirectTreeUpper.hits rows (mask (keys i))=true)
    (impossible : ∀ ids, Subproblem p seed ids →
      (∀ i < n, Sat (mask ids).testBit (negative (keys i))) → False) :
    count p seed ≤ n := by
  let out := (List.range n).map (fun j => mask (keys j))
  have cap := TrivialRectangle.cover_bound good seed out (by
    intro ids real
    apply Classical.byContradiction
    intro missing
    apply impossible ids real
    intro j small
    apply Classical.byContradiction
    intro no
    have inc : below (mask (keys j)) (mask ids) = true := (below_iff _ _).mpr (by
      intro k key
      have mem : k ∈ keys j := by simpa only [bit_mask,decide_eq_true_eq] using key
      cases v : (mask ids).testBit k with
      | true => rfl
      | false => exact (no (negative_holds k mem v)).elim)
    have eq := exact_of_meets good (meets rowEq (complete j small)) real.1 inc
    exact missing (List.mem_map.mpr ⟨j,List.mem_range.mpr small,eq.symm⟩))
  simpa [out] using cap

theorem weaken {a : Nat → Bool} {prior row dead : Nat} (sat : Sat a prior)
    (excluded : ¬Sat a dead) (checked : below prior (row ||| dead)=true) : Sat a row := by
  obtain ⟨k,hk,h⟩ := sat
  have mem := (below_iff _ _).mp checked k hk
  rw [Nat.testBit_or,Bool.or_eq_true] at mem
  exact mem.elim (fun m => ⟨k,m,h⟩) (fun m => (excluded ⟨k,m,h⟩).elim)

theorem none_zero (a : Nat → Bool) : ¬ Sat a 0 := by simp [Sat]

theorem add_dead {a : Nat → Bool} {dead prior u : Nat} (before : ¬Sat a dead)
    (priorOK : Sat a prior) (h : below prior (2^u ||| dead)=true) :
    ¬ Sat a (dead ||| 2^(flip u)) := by
  obtain ⟨k,km,lit⟩ := weaken priorOK before h
  have same : u = k := by simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using km
  subst k
  rintro ⟨k,mem,hk⟩
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at mem
  exact mem.elim (fun old => before ⟨k,old,hk⟩) (fun eq => Lanes.flipped a u lit (eq ▸ hk))

theorem seed_lit {p : Problem} {ids : List Nat} {seed i : Nat} (h : Subproblem p seed ids)
    (selected : seed.testBit i = true) : Sat (mask ids).testBit (2^(2*i+1)) := by
  refine ⟨2*i+1, by simp, ?_⟩
  have bit := (below_iff _ _).mp h.2 i selected
  simpa [Lit, show (2*i+1)/2=i by omega] using bit

theorem bits_eq (xs : List Nat) : mask xs = Sparse.bits xs := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [bit_mask,decide_eq_true_eq,Sparse.bit_mem]

#print axioms bound
#print axioms add_dead
end Census.FiberComplement
