import ChamberDevelopment
import Mathlib.Topology.Compactness.LocallyFinite
namespace Census.ChamberDevelopment.Atlas
open Set Geometry
variable {G : Type*} [Group G] (A : Atlas G)

/-- A compact test set meets finitely many translates of any compact set.
The two finite sets of chamber labels are obtained independently, one
for each compact set. -/
theorem finiteTranslates (p : A.body) [PreconnectedSpace A.body] (cp : IsCompact A.body)
    (data : A.LocalData) (joins : A.ConnectedLabels) {T K : Set Point}
    (small : IsCompact T) (test : IsCompact K) :
    {g : G | ((A.action g '' T) ∩ K).Nonempty}.Finite := by
  let f := fun g : G => A.action g '' A.body
  have lf : LocallyFinite f := A.locallyFinite p cp data joins
  have fT := lf.finite_nonempty_inter_compact small
  have fK := lf.finite_nonempty_inter_compact test
  apply ((fK.prod fT).image (fun pair => pair.1*pair.2⁻¹)).subset
  rintro g ⟨_,⟨y,hy,rfl⟩,hk⟩
  obtain ⟨h,z,eq⟩ := A.chamberCover p cp data joins y
  refine ⟨(g*h,h),⟨⟨_,⟨z.val,z.property,?_⟩,hk⟩,⟨y,⟨z.val,z.property,eq⟩,hy⟩⟩,by simp⟩
  simpa [map_mul] using congrArg (A.action g) eq

#print axioms finiteTranslates
end Census.ChamberDevelopment.Atlas
