import GeometricFacetPlane

/-! Every exposed codimension-one face of a cell in an eligible tiling
has exactly one other incident cell. Codimension is the ordinary
coordinate affine span, so this theorem does not use a facet labeling
or an assumed local cellulation. -/
namespace Census.Geometry.Recovery
open Set

private theorem pair_faces (X : Tiling) {A B F : Cell} (ha : A ∈ X.val) (hb : B ∈ X.val)
    (ne : A ≠ B) (inh : F.Nonempty) (a : F ⊆ A) (b : F ⊆ B) :
    face A (A ∩ B) ∧ face B (A ∩ B) :=
  (X.property.faceToFace A ha B hb ne).resolve_left (inh.mono (subset_inter a b)).ne_empty

theorem segment_meets_facet_plane (X : Tiling) {A B F : Cell} (ha : A ∈ X.val) (hb : B ∈ X.val)
    (cod : codimensionOne F) (fg : F ⊆ A ∩ B) (fa : face A (A ∩ B))
    {x y : Triple} (hx : x ∈ interior (flat '' A)) (hy : y ∈ interior (flat '' B)) :
    ∃ z ∈ segment ℝ x y, z ∈ chartSpan F := by
  let U := flat '' A
  let V := flat '' B
  have left := cell_convex X ha
  have right := cell_convex X hb
  have disj : Disjoint (interior U) (interior V) := by
    apply Set.disjoint_left.mpr
    intro t ht hu
    obtain ⟨s,hs,eq⟩ := interior_subset ht
    subst t
    obtain ⟨j,hj,eq⟩ := interior_subset hu
    obtain rfl := flat_inj eq
    exact face_not_interior fa ⟨hs,hj⟩ (interior_image_pull ht)
  obtain ⟨f,b,lt,gt⟩ := geometric_hahn_banach_open_open left.interior isOpen_interior
    right.interior isOpen_interior disj
  have low : closure (interior U) ⊆ {t | f t ≤ b} :=
    closure_minimal (fun t ht => (lt t ht).le) (isClosed_le f.continuous continuous_const)
  have high : closure (interior V) ⊆ {t | b ≤ f t} :=
    closure_minimal (fun t ht => (gt t ht).le) (isClosed_le continuous_const f.continuous)
  rw [left.closure_interior_eq_closure_of_nonempty_interior ⟨x,hx⟩] at low
  rw [right.closure_interior_eq_closure_of_nonempty_interior ⟨y,hy⟩] at high
  have eq := span_eq_plane cod f.toLinearMap b (by
    intro t ht
    exact le_antisymm (low (subset_closure (mem_image_of_mem flat (fg ht).1)))
      (high (subset_closure (mem_image_of_mem flat (fg ht).2)))) ⟨x,(lt x hx).ne⟩
  obtain ⟨t,ht,pin⟩ := (convex_segment (𝕜 := ℝ) x y).isPreconnected.intermediate_value
    (left_mem_segment ..) (right_mem_segment ..) f.continuous.continuousOn
    (show b ∈ Icc (f x) (f y) from ⟨(lt x hx).le,(gt y hy).le⟩)
  exact ⟨t,ht,eq ▸ (in_plane f.toLinearMap b t).mpr pin⟩

private theorem no_triple (X : Tiling) {A B C F : Cell} (ha : A ∈ X.val) (hb : B ∈ X.val)
    (hc : C ∈ X.val) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (cod : codimensionOne F)
    (inh : F.Nonempty) (sa : F ⊆ A) (sb : F ⊆ B) (sc : F ⊆ C) : False := by
  have abf := pair_faces X ha hb ab inh sa sb
  have acf := pair_faces X ha hc ac inh sa sc
  have bcf := pair_faces X hb hc bc inh sb sc
  have abg := face_geometry cod (subset_inter sa sb) abf.1
  have bgg := face_geometry cod (subset_inter sa sb) abf.2
  have acg := face_geometry cod (subset_inter sa sc) acf.2
  obtain ⟨x,hx⟩ := (cell_convex X ha).interior_nonempty_iff_affineSpan_eq_top.mpr abg.2
  obtain ⟨y,hy⟩ := (cell_convex X hb).interior_nonempty_iff_affineSpan_eq_top.mpr bgg.2
  obtain ⟨z,hz⟩ := (cell_convex X hc).interior_nonempty_iff_affineSpan_eq_top.mpr acg.2
  have off {P G : Cell} (hG : face P G) (s : F ⊆ G) {t : Triple} (ht : t ∈ interior (flat '' P)) :
      t ∉ chartSpan F := by
    intro on
    obtain ⟨v,hv,rfl⟩ := interior_subset ht
    exact face_not_interior hG (by rw [(face_geometry cod s hG).1]; exact ⟨hv,on⟩) (interior_image_pull ht)
  obtain ⟨_,proper,n,b,_,cut⟩ := abf.1
  have wrong : ∃ v ∈ A, n.dot v.val ≠ b := by
    by_contra! h
    apply proper
    rw [cut]; exact Subset.antisymm (fun _ p => p.1) (fun t ht => ⟨ht,h t ht⟩)
  obtain ⟨v,_,neq⟩ := wrong
  have eq := span_eq_plane cod (dotMap n) b (fun t h => by
    have mem : t ∈ A ∩ B := ⟨sa h,sb h⟩; rw [cut] at mem; exact mem.2) ⟨flat v,neq⟩
  let L := dotMap n
  have miss {t : Triple} (h : t ∉ chartSpan F) : L t ≠ b := fun e => h (eq ▸ (in_plane L b t).mpr e)
  have nx := miss (off abf.1 (subset_inter sa sb) hx)
  have ny := miss (off abf.2 (subset_inter sa sb) hy)
  have nz := miss (off acf.2 (subset_inter sa sc) hz)
  have sign {u v : Triple} (hit : ∃ t ∈ segment ℝ u v, t ∈ chartSpan F) :
      (L u < b → ¬ L v < b) ∧ (b < L u → ¬ b < L v) := by
    obtain ⟨t,ht,mem⟩ := hit
    have val := (in_plane L b t).mp (eq ▸ mem)
    constructor
    · intro hu hv
      have h := (convex_halfSpace_lt L.isLinear b).segment_subset hu hv ht
      exact (show L t < b from h).ne val
    · intro hu hv
      have h := (convex_halfSpace_gt L.isLinear b).segment_subset hu hv ht
      exact (show b < L t from h).ne val.symm
  have hxy := sign (segment_meets_facet_plane X ha hb cod (subset_inter sa sb) abf.1 hx hy)
  have hxz := sign (segment_meets_facet_plane X ha hc cod (subset_inter sa sc) acf.1 hx hz)
  have hyz := sign (segment_meets_facet_plane X hb hc cod (subset_inter sb sc) bcf.1 hy hz)
  rcases lt_or_gt_of_ne nx with l|l
  · exact hyz.2 (lt_of_le_of_ne (not_lt.mp (hxy.1 l)) ny.symm) (lt_of_le_of_ne (not_lt.mp (hxz.1 l)) nz.symm)
  · exact hyz.1 (lt_of_le_of_ne (not_lt.mp (hxy.2 l)) ny) (lt_of_le_of_ne (not_lt.mp (hxz.2 l)) nz)

theorem unique_facet_neighbor (X : Tiling) {A F : Cell} (ha : A ∈ X.val)
    (f : face A F) (cod : codimensionOne F) :
    ∃! B : Cell, B ∈ X.val ∧ B ≠ A ∧ A ∩ B = F ∧ face B F := by
  obtain ⟨B,hb,ba,eq,fb⟩ := maximal_face_neighbor X ha (maximal_of_codimension f cod)
  refine ⟨B,⟨hb,ba,eq,fb⟩,?_⟩
  rintro C ⟨hc,ca,eq',_⟩
  by_contra cb
  exact no_triple X ha hc hb ca.symm ba.symm cb cod f.1
    (eq ▸ inter_subset_left) (eq' ▸ inter_subset_right) (eq ▸ inter_subset_right)

#print axioms unique_facet_neighbor
end Census.Geometry.Recovery
