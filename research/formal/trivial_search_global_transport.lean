import P25ForestSlimP0785Eq
import BitRupShared

namespace Census.TrivialForest.RawSlim

theorem final_code : P0785.code = P25SharedRup.P0785.code := funext Eq.code_eq

theorem fromFinal {p : Problem} {limit : Nat}
    (h : TrivialUpperTree.Universal p (P25SharedRup.table P25SharedRup.P0785.code) limit) :
    TrivialUpperTree.Universal p (P25SharedRup.table P0785.code) limit := by
  rw [final_code]
  exact h

#print axioms fromFinal
end Census.TrivialForest.RawSlim
