import BitRupShared

/-! A page uses a small dictionary of earlier masks and appends its own goal masks.
The first two tests bind every local mask back to the true global dictionary.
Only the RUP arithmetic addresses the short local dictionary. -/
namespace Census.P25LocalMask
open Census.BitRup Census.P25UpperChunks Census.P25SharedRup Census.TrivialUpperTree

def oldCheck (code ids raw : Nat → Nat) (start j : Nat) :=
  decide (ids j < start) && decide (raw j = word code (ids j))

def newCheck (code raw : Nat → Nat) (start first j : Nat) :=
  decide (raw (first+j) = word code (start+j))

def rupCheck (raw hints : Nat → Nat) (first j : Nat) :=
  let v := hints j
  Flat.valid raw (first+j) (proof (v/1048576,v%1048576))

theorem extend (a : Nat → Bool) (code ids raw hints : Nat → Nat)
    (start first count : Nat)
    (prior : ∀ i < start, Sparse.Satisfies a (table code i))
    (old : Lanes.segment (oldCheck code ids raw start) 0 first = true)
    (next : Lanes.segment (newCheck code raw start first) 0 count = true)
    (rup : Lanes.segment (rupCheck raw hints first) 0 count = true) :
    ∀ i < start+count, Sparse.Satisfies a (table code i) := by
  have all (j : Nat) (hj : j < first+count) : Sat a (raw j) := by
    induction j using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : k < first
      · have chk := Bool.and_eq_true_iff.mp
            (checkedAt (oldCheck code ids raw start) 0 first k (Nat.zero_le _) (by omega) old)
        rw [of_decide_eq_true chk.2, word_eq]
        exact (Sparse.sat_bits _ _).mpr (prior _ (of_decide_eq_true chk.1))
      · have checked := checkedAt (rupCheck raw hints first) 0 count (k-first)
            (Nat.zero_le _) (by omega) rup
        unfold rupCheck at checked
        rw [Nat.add_sub_of_le (by omega : first≤k)] at checked
        exact Flat.valid_sound a raw k _ (fun r hr => ih r hr (by omega)) checked
  intro i hi
  by_cases h : i < start
  · exact prior i h
  · have eq := of_decide_eq_true (checkedAt (newCheck code raw start first) 0 count
          (i-start) (Nat.zero_le _) (by omega) next)
    change raw (first+(i-start)) = word code (start+(i-start)) at eq
    rw [Nat.add_sub_of_le (by omega : start≤i),word_eq] at eq
    exact (Sparse.sat_bits _ _).mp (eq ▸ all (first+(i-start)) (by omega))

#print axioms extend
end Census.P25LocalMask
