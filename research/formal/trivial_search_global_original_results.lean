import P25UpperOriginal
import P25BoundNode11
import P25SharedP0012Result
import trivial_search_forest_global_sample

/-! Consequences for the original selector with every geometric input discharged. -/
namespace Census.TrivialForest.P25
open TrivialMask P25UpperChunks

theorem excludes258 {ids} (hs : ids ∈ fullSolutions p2_5) : 258 ∉ ids :=
  root_excludes_258 original_valid hs

theorem count258 : count p2_5 (2^258)=0 := by
  apply zero_of
  intro ids sub
  apply excludes258 sub.1
  have b := (below_iff _ _).mp sub.2 258 (by decide +kernel)
  simpa using b

theorem unconditional_leaf25024 : count p2_5 (mask path25024) ≤ 1 :=
  leaf25024_upper original_valid

theorem unconditional_node11 : count p2_5 (mask P25BoundNode11.D) ≤ 4 :=
  P25BoundNode11.upper (fun ids hs =>
    P25SharedRup.P0012.consequence (mask ids).testBit (original_valid ids hs))

#print axioms unconditional_node11
#print axioms count258
#print axioms unconditional_leaf25024
end Census.TrivialForest.P25
