import KleinFlagPush
import OneCapFlags
import OneCapResidueMatrices

/-! Physical flag simplices for every stored absolute frame in both one-cap
systems. No normalization of homogeneous columns is needed. -/
namespace Census.OneCap.ResidueGeo
open Geometry Projective KleinFlagSimplex Set

variable {e : Fin 2} {k : Fin 4}
def placed (a : ResidueData.Row e k) : Data :=
  (simplex (ResidueData.state a)).push (ResidueData.placement (ResidueData.frame a))

theorem product_positive (f : ResidueData.FrameId) : 0 < (ResidueData.placement f).product :=
  KleinFlagSimplex.Data.product_positive (ResidueData.validPlacement f)

theorem valid (a : ResidueData.Row e k) : (placed a).Valid :=
  (simplex _).push_valid (validSimplex _) (ResidueData.validPlacement _) (product_positive _)

theorem adj (a : ResidueData.Row e k) : (placed a).adj =
    prod (adjoint (ResidueData.state a)) (ResidueData.back (ResidueData.frameMat (ResidueData.frame a))) := rfl

theorem corners (a : ResidueData.Row e k) (j : Fin 4) :
    (placed a).corners j = imv (ResidueData.frameMat (ResidueData.frame a)) (OneCap.corners (ResidueData.state a) j) := rfl

theorem body (a : ResidueData.Row e k) :
    (ResidueData.rowMotion (ResidueData.frame a)).toEquiv '' (models e).proto (ResidueData.state a) = (placed a).body :=
  ((simplex _).push_body (validSimplex _) (ResidueData.validPlacement _) (product_positive _)).symm

theorem side (a : ResidueData.Row e k) (r : Fin 4) :
    (ResidueData.rowMotion (ResidueData.frame a)).toEquiv '' (models e).facet r (ResidueData.state a) = (placed a).panel r :=
  ((simplex _).push_panel (validSimplex _) (ResidueData.validPlacement _) (product_positive _) r).symm

#print axioms valid
#print axioms body
end Census.OneCap.ResidueGeo
