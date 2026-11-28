import OneCapResidueGraph
import OneCapAction
import FlagResidueCertificate

/-! Finite developed rank residues for both accepted `p0_0` endpoint tables.
The stored numerical rows reconstruct actual Klein motions, including rows
over equal abstract states with different frames. -/
namespace Census.OneCap
open Geometry FlagDevelopment.Models EndpointContinuation

namespace ResidueData

noncomputable def actualFrame (i : FrameId) : Frame := ⟨(rowMotion i).toEquiv,(rowMotion i).metric⟩

theorem atlas_product (e : Fin 2) (k : Fin 4) (a : Row e k) (r : Fin 4) (hr : r ≠ k) :
    actualFrame (frame (nextRow a r)) = actualFrame (frame a) * (system e).shift r (state a) := by
  obtain ⟨_,src,sft,dst⟩ := edge_checked e k a r hr
  apply Subtype.ext
  have lift := shift_lifts e (state a) r
  have eq : deltaMat (shiftId (proofId a r)) = shiftMat e (state a) r := by
    rw [delta_actual,sft]; rfl
  rw [← eq] at lift
  simpa only [src,dst] using row_product (proofId a r) lift

end ResidueData

noncomputable def rankAtlas (e : Fin 2) (k : Fin 4) :
    (system e).ResidueAtlas k (ResidueData.Row e k) where
  state := ResidueData.state
  frame a := ResidueData.actualFrame (ResidueData.frame a)
  covers q := ⟨_,ResidueData.all_states e k q⟩
  next := ResidueData.nextRow
  target a r h := (ResidueData.edge_checked e k a r h).1
  product := ResidueData.atlas_product e k

noncomputable def rankTable (e : Fin 2) {q : Fin 56} (u : (system e).Lift q) (k : Fin 4) :
    RankTable u k := (rankAtlas e k).table u

#print axioms rankAtlas
#print axioms rankTable
end Census.OneCap
