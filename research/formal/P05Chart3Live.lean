import P05Chart3Quota

namespace Census.P05Chart3.Frontier
open TrivialMask
set_option Elab.async false
set_option maxRecDepth 12000
attribute [local irreducible] fullSolutions

def keep (t : List Nat) := decide (113∉t ∧ 182∉t ∧ 322∉t)
def live (s : List Nat) := (leaves s).filter keep

private theorem drop {i : Nat} {t : List Nat} (mem : i∈t) (known : i∈DeadOptions.P05.options) :
    N t ≤ lowerCount t := (dead t known (by simpa only [bit_mask,decide_eq_true_eq] using mem)).le.trans (Nat.zero_le _)

private theorem enough (s : List Nat) :
    (∀ t∈leaves s, N t≤lowerCount t) ↔ ∀ t∈live s, N t≤lowerCount t := by
  constructor
  · intro h t ht
    exact h t (List.mem_filter.mp ht).1
  · intro h t ht
    by_cases a : 113∈t
    · exact drop a (by decide +kernel)
    by_cases b : 182∈t
    · exact drop b (by decide +kernel)
    by_cases c : 322∈t
    · exact drop c (by decide +kernel)
    exact h t (List.mem_filter.mpr ⟨ht,decide_eq_true ⟨a,b,c⟩⟩)

theorem upper_iff_121 : N [3] ≤ 3096 ↔
    (∀ t∈live [95,49,3], N t ≤ lowerCount t) ∧
    (∀ t∈live [97,49,3], N t ≤ lowerCount t) ∧ N [50,3]≤100 :=
  upper_iff_127.trans (and_congr (enough _) (and_congr_left' (enough _)))

theorem live_lengths : (live [95,49,3]).length=60 ∧ (live [97,49,3]).length=60 := by decide +kernel

#print axioms upper_iff_121
end Census.P05Chart3.Frontier
