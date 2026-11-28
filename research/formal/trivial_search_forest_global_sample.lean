import P25ForestUpper
import trivial_search_forest_align
import P25SharedP0002Result

/-! Ordinary absolute signed-dictionary bindings for a complete 30-row leaf
and the excluded option of the empty-seed root row. -/
namespace Census.TrivialForest.P25
open TrivialMask P25SharedRup BitRup.Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def path25024 := [164,14,80,333,142,117,125,89,266,253,1,365,269,259]
def leaf25024 : Shape 30 1 := .leaf 25024

theorem leaf25024_alignment :
    shapeMatch schema P25.word (P25SharedRup.word P0002.code) 58032 path25024 leaf25024 = true := by
  decide +kernel

theorem leaf25024_upper
    (originals : TrivialUpperTree.Universal p2_5 P25UpperChunks.original 54960) :
    count p2_5 (mask path25024) ≤ 1 :=
  upper_of_checked_dictionary good_p2_5 schema P25.word path25024 leaf25024
    (fun ids hs => P0002.consequence (mask ids).testBit (originals ids hs))
    (P25SharedRup.word_eq _) leaf25024_alignment

def rootExcluded : Fact := negFact P25.word 51844 (schema.row 14) [] 258

theorem root_id : rootExcluded.id=57140 := by decide +kernel
theorem root_alignment :
    factMatch (P25SharedRup.word P0002.code) 58032 rootExcluded = true := by decide +kernel

theorem root_excludes_258
    (originals : TrivialUpperTree.Universal p2_5 P25UpperChunks.original 54960)
    {ids} (hs : ids ∈ fullSolutions p2_5) : 258 ∉ ids := by
  have valid : rootExcluded.Valid p2_5 := valid_of_match
    (fun ids sol => P0002.consequence (mask ids).testBit (originals ids sol))
    (P25SharedRup.word_eq _) root_alignment
  have h := Fact.conclusion valid hs (show rootExcluded.support ⊆ ids from by change ([] : List Nat) ⊆ ids; simp)
  change (mask ids).testBit 258=false at h
  simpa using h

#print axioms leaf25024_upper
#print axioms root_excludes_258
end Census.TrivialForest.P25
