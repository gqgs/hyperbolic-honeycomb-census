import OneCapResiduePairGeometry

/-! An entire physical vertex residue is a checked input to the local
development theorem, including all finite rank paths and both geometric
chart conditions. It applies to any reached translate of any sampled row. -/
namespace Census.OneCap.ResidueSample
open Geometry Projective Set EndpointContinuation FlagDevelopment.Models
open FlagVertexStars FlagStarArithmetic

noncomputable def component : Component (models 0) 3 LocalRow := packetGeometry.component

noncomputable def windows (q : Fin 56) := (models 0).atlasWindows
  (rankAtlas 0) (ridgeMatch 0) (noCommon 0) q

theorem nearReached {q : Fin 56} (u : (system 0).Lift q) (i : LocalRow)
    (hs : u.val.1 = ResidueData.state (embed i)) {x : Point}
    (hx : x ∈ (models 0).body u) (off : x ∉ (models 0).side 3 u) :
    let P := (models 0).panels (windows q)
    x ∈ interior (P.star u x) ∧ ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ j ∈ P.labels u x, ∀ k ∈ P.labels u x, ∀ y ∈ U, y ∈ P.body j → y ∈ P.body k → y ∈ P.contact j k :=
  (component.patch u i hs).nearPoint (windows q) ((models 0).preserves_of_ridges (ridgeMatch 0)) hx off

#print axioms component
#print axioms nearReached
end Census.OneCap.ResidueSample
