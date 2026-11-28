import TrivialPositive
import TrivialMaskLayout

namespace Census.TrivialPositive
open PositiveSearch EndpointPartition
set_option maxHeartbeats 200000
set_option Elab.async false

/-- A small literal table of packed incidence rows avoids constructing
long nested syntax trees for lists of pairs in each stored graph. -/
def unpackEdges : Nat → Nat → List Edge
  | 0, _ => []
  | n+1, v => (v % 1024, (v >>> 10) % 512) :: unpackEdges n (v >>> 19)

def scanOptions (x : Nat) : List Side → Nat → List Nat
  | [], _ => []
  | a::as, k => if a.domain.testBit x then k :: scanOptions x as (k+1)
                 else scanOptions x as (k+1)

private theorem scan_eq (x : Nat) (l : List Side) (k : Nat) :
    scanOptions x l k = (List.range' k l.length).filter
      (fun i => (l[i-k]?.getD default).domain.testBit x) := by
  induction l generalizing k with
  | nil => simp [scanOptions]
  | cons a l ih =>
    simp only [scanOptions,List.length_cons,List.range'_succ,List.filter_cons,Nat.sub_self,
      List.getElem?_cons_zero,Option.getD_some]
    have tail : scanOptions x l (k+1) =
        (List.range' (k+1) l.length).filter
          (fun i => ((a::l)[i-k]?.getD default).domain.testBit x) := by
      rw [ih]
      apply List.filter_congr
      intro i hi
      obtain ⟨z,hz,eq⟩ := List.mem_range'.mp hi
      have shift : i-k = i-(k+1)+1 := by omega
      rw [shift,List.getElem?_cons_succ]
    rw [tail]

def fastGraphRow (p : Problem) (g : Graph) (x : Nat) :=
  (edges g x).map Prod.fst == scanOptions x p.options.toList 0 &&
    (edges g x).all (edgeOK p x)

theorem fastGraph_spec (p : Problem) (g : Graph) (x : Nat) :
    fastGraphRow p g x = graphRow p g x := by
  simp [fastGraphRow,graphRow,scan_eq,owners,List.range_eq_range']
  rfl

/-- Recover the numeric option mask in record j from its first n digit columns. -/
def rowNumber (c : Columns) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if chosen c j n then 2^n else 0) + rowNumber c j n

theorem rowBound (c : Columns) (j n : Nat) : rowNumber c j n < 2^n := by
  induction n with
  | zero => simp [rowNumber]
  | succ n ih =>
    rw [rowNumber,Nat.pow_succ]
    split <;> omega

theorem rowBits (c : Columns) (j n i : Nat) :
    (rowNumber c j n).testBit i = (decide (i < n) && chosen c j i) := by
  induction n with
  | zero => simp [rowNumber]
  | succ n ih =>
    by_cases old : i < n
    · have less : i < n+1 := by omega
      cases h : chosen c j n <;>
        simp [rowNumber,h,old,less,Nat.testBit_two_pow_add_gt old,ih]
    · by_cases same : i = n
      · subst i
        have off := Nat.testBit_lt_two_pow (rowBound c j n)
        cases h : chosen c j n <;> simp [rowNumber,h,Nat.testBit_two_pow_add_eq,off]
      · have hi : n+1 ≤ i := by omega
        have bound : 2^(n+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
        simp [show ¬i<n+1 by omega,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowBound c j (n+1)) bound)]

theorem row_mask (p : Problem) (c : Columns) (j : Nat) :
    rowNumber c j p.options.size = TrivialMask.mask (ids p c j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [rowBits,TrivialMask.bit_mask,ids]

/-- Bit j of this number compares adjacent record indices j and j+1 as
binary option masks. Each higher differing digit takes precedence. -/
def ascending (c : Columns) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let a := c n
    let b := a >>> 1
    let diff := a ^^^ b
    let old := ascending c n
    (b &&& diff) ||| (old ^^^ (old &&& diff))

theorem ascending_bit (c : Columns) (n j : Nat) :
    (ascending c n).testBit j = decide (rowNumber c j n < rowNumber c (j+1) n) := by
  induction n with
  | zero => simp [ascending,rowNumber]
  | succ n ih =>
    have b1 := rowBound c j n
    have b2 := rowBound c (j+1) n
    simp only [ascending,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.add_comm 1 j,ih,rowNumber]
    change _ = decide ((if (c n).testBit j then 2^n else 0) + _ <
      (if (c n).testBit (j+1) then 2^n else 0) + _)
    by_cases h : (c n).testBit j = true <;> by_cases k : (c n).testBit (j+1) = true <;>
      simp_all <;> omega

#print axioms ascending_bit
end Census.TrivialPositive
