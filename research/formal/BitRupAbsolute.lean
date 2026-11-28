import trivial_search_flat
import BitRupLanes

/-! Incremental absolute-ID replay for a learned interval. The earlier theorem
and the current source tickets are the only semantic inputs. -/
namespace Census.P25UpperChunks
open BitRup TrivialMask TrivialUpperTree

def decode (n : Nat) : List Nat := BitRup.Lanes.digits 1024 (n%256) (n/256)

def proof (n : Nat × Nat) : Flat.Proof :=
  ⟨(BitRup.Lanes.digits (2^32) (n.1%256) (n.1/256)).map
      (fun k => (k/1024,k%1024)),n.2⟩

def append (prior current : Nat → List Nat) (start j : Nat) :=
  if j < start then prior j else current (j-start)

def ticket (n : Nat) (ids key : Nat → Nat) (j : Nat) :=
  decide (key j < n ∧ ids (key j) = j)

def work (base : Nat) (known : Nat → Bool) (source learned : Nat → List Nat) (j : Nat) :=
  if j < base then (if known j then source j else [0,1]) else learned j

def check (base j : Nat) (known : Nat → Bool) (raw : Nat → List Nat) (entry : Nat → Nat × Nat) :=
  let h := proof (entry j)
  let ready (k : Nat) := decide (base ≤ k) || known k
  Flat.valid (fun i => Sparse.bits (raw i)) j h &&
    h.units.all (fun e => ready e.1) && ready h.final

theorem checkedAt (test : Nat → Bool) (start count i : Nat) (lo : start≤i) (hi : i<start+count)
    (all : Lanes.segment test start count = true) : test i=true := by
  have h := List.all_eq_true.mp all (i-start) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using h

theorem tautology (a : Nat → Bool) : Sparse.Satisfies a [0,1] := by
  cases h : a 0
  · exact ⟨0, by decide, by simpa [Lit] using h⟩
  · exact ⟨1, by decide, by simpa [Lit] using h⟩

theorem run (a : Nat → Bool) (base start count : Nat) (before : base ≤ start)
    (known : Nat → Bool) (source learned : Nat → List Nat) (entry : Nat → Nat × Nat)
    (original : ∀ i < base, known i=true → Sparse.Satisfies a (source i))
    (previous : ∀ i, base ≤ i → i < start → Sparse.Satisfies a (learned i))
    (all : Lanes.segment (fun j => check base j known (work base known source learned) entry)
      start count = true) :
    ∀ i, base ≤ i → i < start+count → Sparse.Satisfies a (learned i) := by
  let raw := work base known source learned
  have done (i : Nat) (small : i < start+count) : Sat a (Sparse.bits (raw i)) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases src : i < base
      · apply (Sparse.sat_bits _ _).mpr
        by_cases present : known i=true
        · simpa [raw,work,src,present] using original i src present
        · simpa [raw,work,src,present] using tautology a
      · by_cases old : i < start
        · apply (Sparse.sat_bits _ _).mpr
          simpa [raw,work,src] using previous i (by omega) old
        · have ok := checkedAt _ start count i (by omega) small all
          exact Flat.valid_sound a _ i _ (fun k hk => ih k hk (by omega))
            (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  intro i lo hi
  exact (Sparse.sat_bits _ _).mp (by simpa [raw,work,Nat.not_lt.mpr lo] using done i hi)

#print axioms run
end Census.P25UpperChunks
