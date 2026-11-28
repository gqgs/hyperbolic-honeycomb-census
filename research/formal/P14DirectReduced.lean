import P14DirectTransport
import EndpointTransportSeeds
import P14DirectSlices
import trivial_search_p1_4

namespace Census.P14DirectTransport
open TrivialMask P14DirectSlices

attribute [local irreducible] count fullSolutions
set_option maxRecDepth 100000

private theorem pair_mask (i j : Nat) : mask [j, i] = seed i j := by
  simp [mask, PositiveSearch.optionMask, seed]

private theorem transport_pair (i j : Nat) (hi : i < p1_4.options.size)
    (hj : j < p1_4.options.size) :
    cell i j ≤ cell (code.optionAt 9 i) (code.optionAt 9 j) := by
  have bound := compatible.count_seed_le TrivialChain.p1_4.cleanOptions
    TrivialChain.p1_4.cleanOptions good_p1_4 good_p1_4 [j,i] (by simp [hj,hi])
  simpa only [List.map_cons, List.map_nil, pair_mask, cell] using bound

private theorem facts : first.all (fun i => decide (i < p1_4.options.size ∧ code.optionAt 9 i = i)) = true :=
  by decide +kernel

private theorem swap409 : code.optionAt 9 409 = 412 := by decide +kernel
private theorem swap412 : code.optionAt 9 412 = 409 := by decide +kernel

/-- The physical flag relabeling exchanges the two marked fibers; the
three first-row charts stay fixed. This applies to every original selector. -/
theorem cell_swap (i : Nat) (hi : i ∈ first) : cell i 409 = cell i 412 := by
  have props := of_decide_eq_true (List.all_eq_true.mp facts i hi)
  have f := transport_pair i 409 props.1 (by decide)
  have g := transport_pair i 412 props.1 (by decide)
  rw [props.2,swap409] at f
  rw [props.2,swap412] at g
  exact Nat.le_antisymm f g

def retained : List Nat := [408,409,410,411,413]

private theorem exhaustive (j : Nat) (h : j ∈ second) : j ∈ retained ∨ j = 412 := by
  simp only [second, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [retained, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h | h | h <;> simp [h]

private theorem same_proposal : first.all (fun i => decide (proposed i 409 = proposed i 412)) = true :=
  by decide +kernel

/-- Three pairs of equal-mass children reduce the unrestricted upper proof to
fifteen two-chart upper bounds. -/
theorem upper_of_fifteen (h : ∀ i ∈ first, ∀ j ∈ retained, cell i j ≤ proposed i j) :
    (fullSolutions p1_4).length ≤ 29160 := by
  apply upper_of_children
  intro i hi j hj
  rcases exhaustive j hj with mem | rfl
  · exact h i hi j mem
  · rw [←cell_swap i hi, ←of_decide_eq_true (List.all_eq_true.mp same_proposal i hi)]
    exact h i hi 409 (by decide)

#print axioms cell_swap
#print axioms upper_of_fifteen
end Census.P14DirectTransport
