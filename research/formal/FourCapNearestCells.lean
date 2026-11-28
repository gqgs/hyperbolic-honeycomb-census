import FourCapNearest
import FourCapPrimal

namespace Census.FourCap
open Geometry Projective FourCapPrimal

theorem baseTranslated (g : system.G) (b : Fin 5) :
    g.val '' actualCell (baseFace b) = hull (nearest (g.val (cornerPoint (baseCorner b)))) := by
  rw [baseCell_eq_residueHull,hullTransport,← nearestTransport,nearestCorner]
  rfl

#print axioms baseTranslated
end Census.FourCap
