import BitRupTerms

namespace Census.BitRup.Terms

def Prior (rows : Nat → List Nat) (a : Nat → Bool) (n : Nat) :=
  ∀ j < n, Curry a (rows j)

def Span (rows : Nat → List Nat) (a : Nat → Bool) (s n : Nat) :=
  ∀ j, s ≤ j → j < s+n → Curry a (rows j)

theorem previous (rows : Nat → List Nat) (a : Nat → Bool) (s j gap : Nat)
    (bounds : j+gap+1=s) (valid : Prior rows a s) : Curry a (rows j) :=
  valid j (by omega)

theorem single (rows : Nat → List Nat) (a : Nat → Bool) (j : Nat)
    (entry : Curry a (rows j)) : Span rows a j 1 := by
  intro i lo hi
  obtain rfl : j = i := by omega
  exact entry

theorem join (rows : Nat → List Nat) (a : Nat → Bool) (s m n : Nat)
    (first : Span rows a s m) (last : Span rows a (s+m) n) : Span rows a s (m+n) := by
  intro j lo hi
  by_cases h : j < s+m
  · exact first j lo h
  · exact last j (by omega) (by omega)

theorem advance {rows : Nat → List Nat} {a : Nat → Bool} {s n : Nat}
    (before : Prior rows a s) (more : Span rows a s n) : Prior rows a (s+n) := by
  intro i hi
  by_cases h : i < s
  · exact before i h
  · exact more i (by omega) hi

#print axioms advance
end Census.BitRup.Terms
