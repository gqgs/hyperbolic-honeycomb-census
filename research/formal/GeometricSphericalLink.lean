import GeometricSiteTriangles
import GeometricSiteRound

/-! The common directions of two incident cells are an entire exposed face
of each spherical triangle. The angular link is transported to the ordinary
round sphere by the same linear chart for all cells at this site. -/
namespace Census.Geometry.Recovery.SiteSphere
open Set Machine
variable {X : Tiling} {o : Point}

private theorem different {a b : Node X o} (hne : a≠b) : a.2.val≠b.2.val := by
  intro h
  obtain ⟨g,copy,_,_⟩ := a.2.property.2
  have kind := ((intrinsicCorners (h ▸ copy) b.1 o).mp b.2.property.2).1
  rcases a with ⟨i,A⟩
  rcases b with ⟨j,B⟩
  change j=i at kind
  subst j; exact hne (congrArg (Sigma.mk i) (Subtype.ext h))

/-- Equality with the whole supporting section excludes a partial edge
overlap. This includes disjoint spherical patches, where the section is empty. -/
theorem exposed {a b : Node X o} (ne : a≠b) : ∃ l : Triple →ₗ[ℝ] ℝ,
    (∃ z, l z≠0) ∧ (∀ v ∈ patch a, l v.val≤0) ∧
    patch a ∩ patch b = {v ∈ patch a | l v.val=0} := by
  have ca := (corner_peak a.2.property.2).1
  have cb := (corner_peak b.2.property.2).1
  have base : (a.2.val ∩ b.2.val).Nonempty := ⟨o,ca,cb⟩
  obtain ⟨faceA,_⟩ := (X.property.faceToFace a.2.val a.2.property.1 b.2.val b.2.property.1 (different ne)).resolve_left base.ne_empty
  obtain ⟨_,proper,n,B,weak,cut⟩ := faceA
  let l := dotMap n
  have root : l (flat o)=B := ((Set.ext_iff.mp cut o).mp ⟨ca,cb⟩).2
  obtain ⟨x,hx,off⟩ : ∃ x∈a.2.val, n.dot x.val≠B := by
    by_contra! bad
    exact proper (cut.trans (Set.Subset.antisymm (fun _ h => h.1) (fun z h => ⟨h,bad z h⟩)))
  refine ⟨l,⟨flat x-flat o,?_⟩,?_,?_⟩
  · rw [map_sub,sub_ne_zero]; exact fun eq => off (eq.trans root)
  · rintro v ⟨t,tp,p,pc,eq⟩
    have h : l (flat p)≤B := weak p pc
    rw [eq,map_add,map_smul,root] at h
    change B+t*l v.val≤B at h
    by_contra! bad
    linarith only [h,mul_pos tp bad]
  · ext v
    constructor
    · rintro ⟨av,bv⟩
      refine ⟨av,?_⟩
      obtain ⟨s,sp,sv⟩ := av
      obtain ⟨t,tp,tv⟩ := bv
      let r := min s t
      have rp : 0<r := lt_min sp tp
      obtain ⟨p,pa,ep⟩ := at_smaller a rp (min_le_left _ _) sv
      obtain ⟨q,qb,eq⟩ := at_smaller b rp (min_le_right _ _) tv
      have pq := flat_inj (ep.trans eq.symm)
      have h : l (flat p)=B := ((Set.ext_iff.mp cut p).mp ⟨pa,pq ▸ qb⟩).2
      rw [ep,map_add,map_smul,root] at h
      change B+r*l v.val=B at h
      exact (mul_eq_zero.mp (show r*l v.val=0 by linarith only [h])).resolve_left rp.ne'
    · rintro ⟨av,zero⟩
      refine ⟨av,?_⟩
      obtain ⟨t,tp,p,pa,eq⟩ := av
      have h : l (flat p)=B := by rw [eq,map_add,map_smul,zero,smul_zero,add_zero,root]
      exact ⟨t,tp,p,((Set.ext_iff.mp cut p).mpr ⟨pa,h⟩).2,eq⟩

noncomputable def roundPatch (a : Node X o) : Set RoundSphere := (roundSphere o).symm ⁻¹' patch a

theorem patch_closed (a : Node X o) : IsClosed (patch a) := by
  obtain ⟨f,_,_,rule⟩ := patch_triangle a
  have eq : patch a=⋂ r : Fin 3, {v : Sphere o | 0≤(edgeBasis f).repr v.val r} := by
    ext v; rw [mem_iInter]; exact rule v
  rw [eq]
  apply isClosed_iInter
  intro r
  exact isClosed_le continuous_const (((edgeBasis f).coord r).continuous_of_finiteDimensional.comp continuous_subtype_val)

theorem round_closed (a : Node X o) : IsClosed (roundPatch a) :=
  (patch_closed a).preimage (roundSphere o).symm.continuous

theorem round_cover (ho : site X.val o) (z : RoundSphere) : ∃ a : Node X o, z∈roundPatch a :=
  patch_covers ho ((roundSphere o).symm z)

theorem round_disjoint {a b : Node X o} (hne : a≠b) :
    Disjoint (interior (roundPatch a)) (interior (roundPatch b)) := by
  change Disjoint (interior ((roundSphere o).symm ⁻¹' patch a)) (interior ((roundSphere o).symm ⁻¹' patch b))
  rw [←Homeomorph.preimage_interior,←Homeomorph.preimage_interior]
  exact Disjoint.preimage _ (interiors_disjoint hne)

#print axioms round_closed
#print axioms exposed
#print axioms round_cover
#print axioms round_disjoint
end Census.Geometry.Recovery.SiteSphere
