import OneCapResidueVerified
import ResidueFanMatrix
import OneCapData

/-! Interpret the checked primitive matrices as actual permutations. -/
namespace Census.OneCap.ResidueData
open Projective Geometry

def placement (f : FrameId) : Placement :=
  let a := frameMat f
  let m := frameFactor f
  ⟨a,back a,m,49*m,7*m⟩

private theorem gram4_eq (a : ZMatrix) (i j) : gram4 a i j = gram a i j := by
  simp only [gram4,fourSum,gram,Fin.sum_univ_four,rawWeight,weight]
private theorem mul4_eq (a b : ZMatrix) (i j) : mul4 a b i j = prod a b i j := by
  simp only [mul4,fourSum,prod,Fin.sum_univ_four]

theorem validPlacement (f : FrameId) : (placement f).Valid := by
  have test := frame_pass f
  simp only [frameOK,Bool.and_eq_true,testSim,decide_eq_true_eq,gram4_eq,mul4_eq] at test
  obtain ⟨⟨⟨fp,ff,fg⟩,ip,ifut,ig⟩,np,l,r⟩ := test
  exact ⟨⟨fp,fg,ff⟩,⟨ip,ig,ifut⟩,np,l,r⟩

noncomputable def rowMotion (f : FrameId) : Motion := (placement f).motion (validPlacement f)

theorem row_lifts (f : FrameId) : ResidueFan.Lifts (frameMat f) (rowMotion f).toEquiv :=
  ResidueFan.lifts_act (validPlacement f).forwardSim (fun _ => rfl)

theorem row_product (i : ProductId) {delta : Equiv.Perm Point}
    (lift : ResidueFan.Lifts (deltaMat (shiftId i)) delta) :
    (rowMotion (resultId i)).toEquiv = (rowMotion (sourceId i)).toEquiv * delta := by
  obtain ⟨pos,eq⟩ := of_decide_eq_true (product_pass i)
  exact ResidueFan.lifts_unique (row_lifts _) (ResidueFan.lifts_comp pos (fun j k => (mul4_eq _ _ _ _).symm.trans (eq j k)) (row_lifts _) lift)

#print axioms row_product
end Census.OneCap.ResidueData
