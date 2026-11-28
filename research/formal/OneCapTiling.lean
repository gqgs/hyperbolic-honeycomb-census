import OneCapTilingFromPackets
import OneCapBulkGeometry

/-! Complete coarse model-cell realizations for the two accepted one-cap
endpoints, using the certified numerical packets of their actual gallery
developments. -/
namespace Census.OneCap
open Geometry

theorem eligible (e : Fin 2) : Eligible (Coarse.family e 0) :=
  eligible_of_packets Bulk.packet (fun _ _ => rfl) e

theorem origin_star (e : Fin 2) : Coarse.OriginStar e :=
  (rooted_eligible_of_packets Bulk.packet (fun _ _ => rfl) e).2

noncomputable def tiling (e : Fin 2) : Tiling := ⟨Coarse.family e 0,eligible e⟩

#print axioms eligible
end Census.OneCap
