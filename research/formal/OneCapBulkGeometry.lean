import OneCapComponentPacket
import OneCapBulkChecks
import OneCapBulkSemantics
import OneCapBulkScoreCover

/-! Assemble certified row embeddings, lifted physical flag columns,
supporting separators, exact galleries and tangent cone covers into one
geometric packet per connected omitted-rank component. -/
namespace Census.OneCap.Bulk
open Projective Geometry FlagStarArithmetic
set_option maxRecDepth 80000
set_option maxHeartbeats 0

theorem inputCorner_eq (q : Fin 56) : ∀ r h, inputCorner q r h = OneCap.corners q r h := by
  fin_cases q <;> decide +kernel

theorem embed_injective (b : ComponentId) : Function.Injective (embed b) := by
  intro i j eq
  have ev := congrArg Fin.val eq
  rw [embed_val,embed_val] at ev
  exact Fin.ext (Nat.add_left_cancel ev)

theorem physicalColumn (b : ComponentId) (i : Row b) (r h : Fin 4) :
    (ResidueGeo.placed (embed b i)).corners r h = factor b i r * coordinate b i r h := by
  have test := raw_column b i r h
  simp only [inputCorner_eq] at test
  rw [ResidueGeo.corners]
  simpa only [imv,Fin.sum_univ_four,ResidueData.fourSum] using test

def packet (b : ComponentId) : ResidueGeo.Packet (endpoint b) (omitted b) (Row b) where
  embed := embed b
  injective := embed_injective b
  start := ⟨0,Nat.zero_lt_succ _⟩
  next := fastNext b
  edge := next_edge b
  coordinate := coordinate b
  factor := factor b
  positive := factor_pos b
  columns := physicalColumn b
  sep := sep b
  common := common b
  tip := pairTip b
  on := pairOn b
  off := pairOff b
  word := word b
  path := pairPath b
  allowed := pairAllowed b
  cones := .scores (coverByScores b (physicalColumn b))

#print axioms physicalColumn
#print axioms packet
end Census.OneCap.Bulk
