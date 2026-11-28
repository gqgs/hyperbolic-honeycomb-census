import GeometricFlagFacet
/-! A point which is a unique affine maximizer on an exposed face of
a model cell is a metric corner of that cell. Thus a corner on a
shared face remains a corner when the owner changes. -/
namespace Census.Geometry.Recovery
open Projective Set

private def normal4 (n : V) (b : ℝ) : R4 := four n.x n.y n.z (-b)
private theorem eval (n : V) (b : ℝ) (p : Point) :
    linear (normal4 n b) (hom p.val)=n.dot p.val-b := by
  simp [linear,hom,normal4,four,V.dot,Fin.sum_univ_four,sub_eq_add_neg]

theorem peak_on_native_face {k : Kind} {F : Cell} {x : Point} (fac : face (solid k) F)
    (peak : Peak F x) : seed k x := by
  classical
  obtain ⟨_,_,n,b,sup,cut⟩ := fac
  obtain ⟨xin,m,strict⟩ := peak
  let S := {y : Point | seed k y}
  let T := {y : Point | y∈S ∧ linear (normal4 n b) (hom y.val)=0}
  have sub (y : Point) (hy : y∈T) : y∈F := by
    rw [cut]
    refine ⟨seedSolid hy.1,?_⟩
    have zero := hy.2
    rwa [eval,sub_eq_zero] at zero
  have active : x∈hull T := by
    have mem := xin
    rw [cut] at mem
    apply SiteSolids.exposed_vertices S (finiteModelSites k) (normal4 n b)
    · exact fun y hy => (eval n b y) ▸ sub_nonpos.mpr (sup y (seedSolid hy))
    · exact (solid_hull k) ▸ mem.1
    · rw [eval,mem.2,sub_self]
  have finite : T.Finite := (finiteModelSites k).subset fun _ hy => hy.1
  have nonempty : T.Nonempty := by
    by_contra! bad
    have h := active (normal4 ⟨0,0,0⟩ (-1)) (fun t ht => False.elim (bad ▸ ht : t ∈ (∅ : Cell)))
    rw [eval] at h; norm_num [V.dot] at h
  obtain ⟨y,hy,maximal⟩ := Set.exists_max_image T (fun t : Point => m.dot t.val) finite nonempty
  have bound := active (normal4 m (m.dot y.val)) (fun z hz =>
    (eval m (m.dot y.val) z) ▸ sub_nonpos.mpr (maximal z hz))
  rw [eval,sub_nonpos] at bound
  have same : y=x := by by_contra ne; exact (strict y (sub y hy) ne).not_ge bound
  exact same ▸ hy.1

theorem peak_on_face_corner {A F : Cell} {x : Point} {k : Kind} {g : Motion}
    (copy : modelCopy A k g) (faceF : face A F) (point : Peak F x) : corner k A x := by
  have p := point.transported g.inv
  have h := MetricHalfspace.face_image g.inv faceF
  change face (g.toEquiv.symm '' A) (g.toEquiv.symm '' F) at h
  rw [copy,g.toEquiv.symm_image_image] at h
  exact ⟨g,copy,g.toEquiv.symm x,peak_on_native_face h p,g.toEquiv.apply_symm_apply x⟩

theorem across_corner {A B F : Cell} {k j : Kind} {g : Motion} {x : Point}
    (old : corner k A x) (copy : modelCopy B j g) (f : face B F) (sub : F ⊆ A) (hx : x∈F) :
    corner j B x := peak_on_face_corner copy f ((corner_peak old).restrict sub hx)

#print axioms across_corner
end Census.Geometry.Recovery
