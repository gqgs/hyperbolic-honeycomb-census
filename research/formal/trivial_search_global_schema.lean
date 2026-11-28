import trivial_search_global_cut
import P25ForestWords

/-! The concrete row schema and random-access words needed for new canonical
proofs. No earlier full positive-shape proof is imported by numerical tests. -/
namespace Census.TrivialForest.GlobalCut
def p25schema : Schema p2_5 30 where
  row j := p2_5.rows.get j
  real j := List.get_mem p2_5.rows j
  covers _ h := List.mem_iff_get.mp h
  nonempty j := by
    have h : p2_5.rows.all (fun r => decide (0 < r.length))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h _ (List.get_mem p2_5.rows j))
end Census.TrivialForest.GlobalCut
