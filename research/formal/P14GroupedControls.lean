import GroupedP14I3J413NodeData

namespace Census.P14GroupedControls
open GroupedP14 GroupedP14I3J413 TrivialMask DirectGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

private def changedRoot (f : Node → Node) : GroupedRowTree.Data :=
  { d with node := fun j => if j = 3012 then f (node j) else node j }

/-- The input row and the accepted chart choices determine the full upper sum. -/
theorem rejects_lower_total :
    GroupedRowTree.ok p1_4 (changedRoot (fun n => {n with total := 367})) 3012 = false := by
  decide +kernel

/-- Omitting a retained option without a certified exclusion fails the row check. -/
theorem rejects_missing_child :
    GroupedRowTree.ok p1_4 (changedRoot (fun n => {n with edges := n.edges.tail})) 3012 = false := by
  decide +kernel

/-- An empty propagation tape cannot certify that the required selection is impossible. -/
theorem rejects_empty_reason :
    GroupedRowTree.exclusionCheck db limit ⟨0,4⟩ [(2,[])] = false := by decide +kernel

#print axioms rejects_lower_total
#print axioms rejects_missing_child
#print axioms rejects_empty_reason
end Census.P14GroupedControls
