import FlagCommonFace
import RegisterGaugeFrames

/-! Exact common-face reduction in the same seven shape gauges used by
every passing supplied endpoint. The remaining geometric input is named
explicitly as a same-point gallery implication. -/
namespace Census.RegisterGauge
open Geometry Projective Set EndpointRegister FlagDevelopment.Models
variable {p : Problem} {e : Nat}

noncomputable def ranked (hp : p ∈ suppliedTables) (a : Accepted p e) : RankedSimplices (models hp a) where
  shape x := proto (stateType x)
  valid x := validProto (stateType x)
  proto _ := rfl
  facet _ _ := rfl
  cornerMatch x r t h := common_vertex hp a r x t h
  hullShift x r S := image_hull (placement_valid (key a r x)) S

theorem common_face_of_contacts (hp : p ∈ suppliedTables) (a : Accepted p e) (q : Fin p.n)
    (windows : ∀ u : (system hp a).Lift q, (models hp a).Window u)
    (real : ∀ i j : (system hp a).Lift q, (models hp a).body i ∩ (models hp a).body j ⊆ (models hp a).contact i j)
    (i j : (system hp a).Lift q) :
    (models hp a).body i ∩ (models hp a).body j =
      hull ((ranked hp a).corner i '' {r | (ranked hp a).corner i r = (ranked hp a).corner j r}) :=
  (ranked hp a).common_face windows ((models hp a).preserves_of_ridges (ridgeMatch hp a)) real i j

#print axioms common_face_of_contacts
end Census.RegisterGauge
