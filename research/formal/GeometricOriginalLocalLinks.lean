import GeometricLocalFanRecognition
import LocalFanArchiveResult
import GeometricLocalFanArchiveDistinct

namespace Census.Geometry.Recovery.SiteSphere.ArchiveLink
open Machine FanRecognition Census.LocalFanTrace Census.LocalFanTrace.Packet

/-- Every actual material site has, as its entire collection of unordered
spherical triangles, one original archive configuration in an orthogonal frame. -/
theorem actual_coordinates {X : Tiling} {o : Point} (ho : site X.val o) :
    ∃ c : Fin 6, ∃ F : Triple ≃ₗ[ℝ] Triple, (∀ x y, dot (F x) (F y)=dot x y) ∧
      Set.range (fun u : AtSite X.val o => VertexFan.vertexSet F u.val)=originalTriangles c := by
  obtain ⟨f,hf,j,hj⟩ := actual_link ho
  obtain ⟨R,metric,matchFaces⟩ := target_of_class j
  let S := LinearEquiv.ofBijective (registerFrame f.val) (register_bijective f.val hf)
  let F := S.trans R.symm
  have eq : Set.range (fun u : AtSite X.val o => VertexFan.vertexSet S u.val)=
      (fun C : Set Triple => R '' C) '' originalTriangles (classOf j) := hj.trans matchFaces
  have row (u : AtSite X.val o) : VertexFan.vertexSet F u.val=R.symm '' VertexFan.vertexSet S u.val := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  refine ⟨classOf j,F,?_,?_⟩
  · intro x y
    have m := metric (R.symm (S x)) (R.symm (S y))
    simp only [LinearEquiv.apply_symm_apply] at m
    exact m.symm.trans (register_metric f.val hf x y)
  · ext C
    constructor
    · rintro ⟨u,rfl⟩
      have h := Set.mem_range_self (f:=fun v : AtSite X.val o => VertexFan.vertexSet S v.val) u
      rw [eq] at h
      obtain ⟨D,mem,e⟩ := h
      change VertexFan.vertexSet F u.val ∈ _
      change R '' D=VertexFan.vertexSet S u.val at e
      rw [row,←e]
      exact (R.toEquiv.symm_image_image D).symm ▸ mem
    · intro mem
      have h : R '' C ∈ (fun D : Set Triple => R '' D) '' originalTriangles (classOf j) := ⟨C,mem,rfl⟩
      rw [←eq] at h
      obtain ⟨u,e⟩ := h
      refine ⟨u,?_⟩
      change VertexFan.vertexSet F u.val=C
      change VertexFan.vertexSet S u.val=R '' C at e
      rw [row,e]
      exact R.toEquiv.symm_image_image C

def IsClass (X : Tiling) (o : Point) (c : Fin 6) : Prop :=
  ∃ F : Triple ≃ₗ[ℝ] Triple, (∀ x y, dot (F x) (F y)=dot x y) ∧
      Set.range (fun u : AtSite X.val o => VertexFan.vertexSet F u.val)=originalTriangles c

/-- The archive index depends only on the actual site. Both orientations
of the orthogonal frame are included in the uniqueness assertion. -/
theorem unique_class {X : Tiling} {o : Point} (ho : site X.val o) : ∃! c, IsClass X o c := by
  obtain ⟨c,F,mF,hF⟩ := actual_coordinates ho
  refine ⟨c,⟨F,mF,hF⟩,?_⟩
  rintro b ⟨H,mH,hH⟩
  let T := H.symm.trans F
  apply archive_class_unique T
  · intro x y
    change dot (F (H.symm x)) (F (H.symm y))=_
    rw [mF,←mH]
    simp
  · rw [←hH,←hF]
    have row (u : AtSite X.val o) : T '' VertexFan.vertexSet H u.val=VertexFan.vertexSet F u.val := by
      ext x
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,congrArg F (H.symm_apply_apply _).symm⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,congrArg F (H.symm_apply_apply _)⟩
    ext C
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,(row u).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,⟨u,rfl⟩,row u⟩

#print axioms unique_class
#print axioms actual_coordinates
end Census.Geometry.Recovery.SiteSphere.ArchiveLink
