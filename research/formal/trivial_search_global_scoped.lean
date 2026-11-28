import trivial_search_global_schema
import trivial_search_global_range
import P25ForestPackedRange
import P25ForestPrefixMask

namespace Census.TrivialForest.P25Scoped
open GlobalCut TrivialMask

theorem width (j : Fin 30) : (p25schema.row j).length ≤ 30 := by
  have ok : p2_5.rows.all (fun r => decide (r.length≤30))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.get_mem p2_5.rows j))

theorem bound {n} (D : List Nat) (t : Shape 30 n) (small : IdRange.inside 24864 t=true)
    (ok : shapeMatch p25schema P25.word (P25SharedRup.word RawSlim.P0785.code) 859057 D t=true)
    (known : TrivialUpperTree.Universal p2_5 (P25SharedRup.table P25SharedRup.P0078.code) 135856) :
    count p2_5 (mask D) ≤ n :=
  IdRange.upper good_p2_5 p25schema P25.word D t known _ RawSlim.prefix_mask ok
    (IdRange.bound p25schema P25.word 24864 135856 width PackedRange.cap D t small)

#print axioms bound
end Census.TrivialForest.P25Scoped
