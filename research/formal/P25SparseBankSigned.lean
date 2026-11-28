import P25SparseSigned
import P25SharedSteps0097_0393Selectors

namespace Census.TrivialForest.P25Sparse

theorem signed : Signed :=
  signed_of_bank (limit := 458416) (by decide) P25SharedRup.I0097_0393.selectors

#print axioms signed
end Census.TrivialForest.P25Sparse
