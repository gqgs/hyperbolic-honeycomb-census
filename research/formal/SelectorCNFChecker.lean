import SelectorCNFRules

namespace Census.SelectorCNF
open Std.Sat

def entryOK (p : Problem) (bans : List (List Nat)) (naming : Nat → Var)
    (row : CNF.Clause Nat × Rule) :=
  decide (row.2.OK p bans ∧ decodeClause naming row.1 = row.2.literals p)

/-- The checked list is paired positionally with the very same raw CNF
used by the refutation. Extra witnesses are harmless; missing ones fail. -/
theorem certified_of_zip {p : Problem} {bans : List (List Nat)} {naming : Nat → Var}
    {C : CNF Nat} {rules : List Rule} (lengths : C.length ≤ rules.length)
    (rows : (C.zip rules).all (entryOK p bans naming) = true) : Certified p bans naming C := by
  intro c hc
  have subs : (C.zip rules).map Prod.fst = C := List.map_fst_zip lengths
  obtain ⟨⟨c',r⟩,hr,eq⟩ := List.mem_map.mp (subs ▸ hc)
  subst c
  exact ⟨r,of_decide_eq_true (List.all_eq_true.mp rows _ hr)⟩

#print axioms certified_of_zip
end Census.SelectorCNF
