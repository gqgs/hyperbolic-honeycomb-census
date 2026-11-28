import P14DirectReduced
import P14DirectPair409

namespace Census.P14DirectPair409
open TrivialMask P14DirectSlices P14DirectTransport
attribute [local irreducible] count fullSolutions

theorem exact292_partner : cell 1 412 = 292 :=
  (cell_swap 1 (by decide)).symm.trans exact292

def otherColumns : List Nat := [408,410,411,413]

private theorem extract_pair (f : Nat → Nat → Nat) (n : Nat)
    (total : n = (first.map (fun i => (second.map (f i)).sum)).sum)
    (pair : ∀ i ∈ first, f i 409 = f i 412) (exactMass : f 1 409 = 292) :
    n = 584 + (first.map (fun i => (otherColumns.map (f i)).sum)).sum +
      2 * (f 2 409 + f 3 409) := by
  have h1 := pair 1 (by decide)
  have h2 := pair 2 (by decide)
  have h3 := pair 3 (by decide)
  simp only [first,second,otherColumns,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero] at total ⊢
  omega

/-- The 584 markings on the two completed fibers are disjoint. Fourteen
unrestricted two-chart counts, two with multiplicity two, give the exact
remainder for the entire original selector. -/
theorem full_after_pair : (fullSolutions p1_4).length =
    584 + (first.map (fun i => (otherColumns.map (cell i)).sum)).sum +
      2 * (cell 2 409 + cell 3 409) :=
  extract_pair cell _ original cell_swap exact292

/-- One certified pair and the three relabeling identities leave fourteen
independent original two-chart upper bounds for the complete p1_4 upper. -/
theorem upper_of_fourteen
    (h : ∀ i ∈ first, ∀ j ∈ retained, (i,j) ≠ (1,409) → cell i j ≤ proposed i j) :
    (fullSolutions p1_4).length ≤ 29160 := by
  apply upper_of_fifteen
  intro i hi j hj
  by_cases same : (i,j) = (1,409)
  · have i_eq := congrArg Prod.fst same
    have j_eq := congrArg Prod.snd same
    change i = 1 at i_eq
    change j = 409 at j_eq
    subst i
    subst j
    exact Nat.le_of_eq exact292
  · exact h i hi j hj same

#print axioms exact292
#print axioms exact292_partner
#print axioms full_after_pair
#print axioms upper_of_fourteen
end Census.P14DirectPair409
