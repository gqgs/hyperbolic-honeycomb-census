import FlagScoreCover
import OneCapBulkAdjacency
import OneCapBulkSemantics
import OneCapResidueGeo

/-! The 54 physical stars are complete by maximization of certified
homogeneous scores. Each actual adjacent pair changes exactly the ranked
corner excluded by its shared panel. -/
namespace Census.OneCap.Bulk
open Geometry Projective FlagStarArithmetic

def coverByScores (b : ComponentId)
    (physical : ∀ (i : Row b) (r h : Fin 4), (ResidueGeo.placed (embed b i)).corners r h =
      factor b i r * coordinate b i r h) :
    ScoreCover (fun i : Row b => ResidueGeo.placed (embed b i)) (omitted b) := by
  have gap (i j : Row b) (t : Fin 4) :
      atCorner (ResidueGeo.placed (embed b i)) (sep b i j) t =
      factor b i t * ∑ k, sep b i j k * coordinate b i t k := by
    simp only [atCorner,physical,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine ⟨score b,fun i r => fastNext b i r.val,fun i => ResidueGeo.valid _,?_,?_⟩
  · intro i r t ht
    change atCorner _ (sep b i (fastNext b i r.val)) t = 0
    have same := (edgeSigns_all b i r.val r.property t).mpr ht
    rw [gap,(pairOn b i _ t same).2,mul_zero]
  · intro i r
    change 0 < atCorner _ (sep b i (fastNext b i r.val)) r.val
    have ne : ¬ common b i (fastNext b i r.val) r.val :=
      fun eq => ((edgeSigns_all b i r.val r.property r.val).mp eq) rfl
    rw [gap]
    exact mul_pos (factor_pos b i r.val) (pairOff b i _ r.val ne).1

#print axioms coverByScores
end Census.OneCap.Bulk
