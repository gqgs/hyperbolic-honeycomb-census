import P25SparseGraftBounds
import P25Bound24863
import P25TermsP0078Result
import P25UpperOriginal

namespace Census.TrivialForest.P25Sparse
open TrivialMask P25Canonical51844K8Slim

theorem canonicalGrafts : Grafts := by
  have bank : LowBank := fun ids sol =>
    P25Terms.P0078.consequence (mask ids).testBit (P25UpperChunks.original_valid ids sol)
  exact ⟨lowZero bank,lowFirst bank,lowEdge bank,scoped24863 bank⟩

#print axioms canonicalGrafts
end Census.TrivialForest.P25Sparse
