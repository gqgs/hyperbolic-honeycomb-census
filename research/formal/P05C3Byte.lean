import BitRup

namespace Census.P05C3Byte
open BitRup
set_option Elab.async false

def field (w n k : Nat) := n / 2^(w*k) % 2^w

def digits (b : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => v%b :: digits b n (v/b)

def Region (w : Nat → Nat) (a n : Nat) :=
  ∀ j, a≤j → j<a+n → ∃ st : Step, pass w 11 j st=true

theorem region {w : Nat → Nat} {st : Nat → Step} {a n : Nat}
    (h : (List.range n).all (fun d => pass w 11 (a+d) (st (a+d)))=true) :
    Region w a n := by
  intro j lo hi
  have q := List.all_eq_true.mp h (j-a) (List.mem_range.mpr (show j-a<n by omega))
  exact ⟨st j,by simpa only [Nat.add_sub_of_le lo] using q⟩

theorem join {w a n m} (x : Region w a n) (y : Region w (a+n) m) : Region w a (n+m) := by
  intro j lo hi
  by_cases h : j<a+n
  · exact x j lo h
  · exact y j (by omega) (by omega)

#print axioms region
end Census.P05C3Byte
