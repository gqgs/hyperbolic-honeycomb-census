import BitRupAbsolute
import P25UpperOriginalData

/-! Scalar, absolute-ID learned pages. The original clause dictionary is shared
by every page. Each numeric check imports only data, not previous proof terms. -/
namespace Census.P25SharedRup
open BitRup P25UpperChunks TrivialUpperTree

def maskDigits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => (1 <<< (w%1024)) ||| maskDigits n (w/1024)

theorem maskDigits_eq (n w : Nat) :
    maskDigits n w = Sparse.bits (Lanes.digits 1024 n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change (1 <<< (w%1024)) ||| maskDigits n (w/1024) =
      Sparse.bits ((w%1024)::Lanes.digits 1024 n (w/1024))
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_or,Bool.or_eq_true,Sparse.bit_mem,Sparse.bit_mem,List.mem_cons]
    simp [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm]

def originalMask (j : Nat) :=
  let c := originalCode j
  maskDigits (c%64) (c/64)

theorem originalMask_eq (j : Nat) : originalMask j = Sparse.bits (original j) := maskDigits_eq _ _

def base := 54960
def table (code : Nat → Nat) (i : Nat) : List Nat :=
  if i<base then original i else decode (code i)

def word (code : Nat → Nat) (i : Nat) :=
  if i<base then originalMask i else let c:=code i; maskDigits (c%256) (c/256)

theorem word_eq (code : Nat → Nat) (i : Nat) : word code i = Sparse.bits (table code i) := by
  by_cases h:i<base
  · simp [word,table,h,originalMask_eq]
  · simp [word,table,h,decode,maskDigits_eq]

def valid (code h : Nat → Nat) (j : Nat) :=
  let v := h j
  Flat.valid (word code) j (proof (v/1048576,v%1048576))

theorem transfer (a : Nat → Bool) (code old hints : Nat → Nat) (lo count : Nat)
    (early : ∀ j, base ≤ j → j < lo → code j = old j)
    (initial : ∀ i<lo, Sparse.Satisfies a (table old i))
    (ok : Lanes.segment (valid code hints) lo count = true) :
    ∀ i < lo+count, Sparse.Satisfies a (table code i) := by
  intro i hi
  apply (Sparse.sat_bits _ _).mp
  rw [←word_eq]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases prior : i<lo
    · rw [word_eq, Sparse.sat_bits]
      have eq : table code i = table old i := by
        by_cases src : i<base
        · simp only [table,if_pos src]
        · simp only [table,if_neg src,early i (by omega) prior]
      rw [eq]; exact initial _ prior
    · exact Flat.valid_sound a _ i _ (fun j hj => ih j hj (by omega))
        (checkedAt _ lo count i (by omega) hi ok)

#print axioms transfer
end Census.P25SharedRup
