import KleinDevelopment

/-! For any eligible tiling, the closed incident cells cover a whole
neighborhood of each point. An exposed face has no interior point of
its owner, so another cell meets the owner at each point of the face. -/
namespace Census.Geometry.Recovery
open Set Filter Topology

theorem incident_neighborhood (X : Tiling) (x : Point) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ B ∈ X.val, y ∈ B → x ∈ B := by
  classical
  let R := coshSq origin x + 1
  let cells : Set Cell := {B | B ∈ X.val ∧ ∃ y ∈ B, coshSq origin y ≤ R}
  let omitted := ((X.property.locallyFinite R).toFinset).filter (fun B => x ∉ B)
  let U := {y : Point | coshSq origin y < R} ∩ ⋂ B ∈ omitted, Bᶜ
  have cut : {y : Point | coshSq origin y < R} ∈ 𝓝 x :=
    (isOpen_lt (continuousCosh origin) continuous_const).mem_nhds (by dsimp [R]; linarith)
  have avoid : (⋂ B ∈ omitted, Bᶜ) ∈ 𝓝 x := by
    apply Filter.biInter_mem omitted.finite_toSet |>.mpr
    intro B hB
    obtain ⟨h,n⟩ := Finset.mem_filter.mp hB
    have hc : B ∈ cells := (X.property.locallyFinite R).mem_toFinset.mp h
    exact (compactCell X hc.1).isClosed.isOpen_compl.mem_nhds n
  refine ⟨U,inter_mem cut avoid,?_⟩
  intro y hy B hb hby
  by_contra no
  have c : B ∈ cells := ⟨hb,y,hby,hy.1.le⟩
  have b : B ∈ omitted := Finset.mem_filter.mpr ⟨(X.property.locallyFinite R).mem_toFinset.mpr c,no⟩
  exact (mem_iInter₂.mp hy.2 B b) hby

private theorem face_subset' {A F : Cell} (h : face A F) : F ⊆ A := by
  obtain ⟨_,_,n,b,_,cut⟩ := h
  rw [cut]
  exact fun _ hy => hy.1

theorem face_not_interior {A F : Cell} (h : face A F) {x : Point} (hx : x ∈ F) : x ∉ interior A := by
  rintro inside
  obtain ⟨_,proper,n,b,le,cut⟩ := h
  rw [cut] at hx
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ A, n.dot z.val < b := by
    by_contra! all
    apply proper
    rw [cut]
    exact Subset.antisymm (fun _ h => h.1) (fun z h => ⟨h,le_antisymm (le z h) (all z h)⟩)
  let ray := fun t : ℝ => (1+t) • flat x - t • flat z
  have cont : Continuous ray := by dsimp [ray]; fun_prop
  have at0 : ray 0 = flat x := by simp [ray]
  have op : IsOpenMap flat := ballOpen.isOpenMap_subtype_val.comp coordinateHomeomorph.isOpenMap
  have near : ray ⁻¹' (flat '' interior A) ∈ 𝓝 (0 : ℝ) :=
    ((op _ isOpen_interior).preimage cont).mem_nhds (by
      change ray 0 ∈ flat '' interior A
      rw [at0]
      exact mem_image_of_mem _ inside)
  obtain ⟨d,hd,small⟩ := Metric.mem_nhds_iff.mp near
  have half : d/2 ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
    exact half_lt_self hd
  obtain ⟨y,hy,eq⟩ := small half
  have value : n.dot y.val = (1+d/2)*n.dot x.val - d/2*n.dot z.val := by
    change n.dot (vec (flat y)) = _
    rw [eq]
    dsimp [ray,vec,flat,xyz,V.dot]
    ring
  have bound := le y (interior_subset hy)
  rw [value,hx.2] at bound
  nlinarith only [bound,mul_pos hd (sub_pos.mpr hz')]

theorem face_point_neighbor (X : Tiling) {A F : Cell} (ha : A ∈ X.val)
    (f : face A F) {x : Point} (hx : x ∈ F) :
    ∃ B ∈ X.val, B ≠ A ∧ x ∈ A ∩ B ∧ face A (A ∩ B) ∧ face B (A ∩ B) := by
  obtain ⟨U,near,star⟩ := incident_neighborhood X x
  have out : ∃ y ∈ U, y ∉ A := by
    by_contra! all
    exact face_not_interior f hx (mem_interior_iff_mem_nhds.mpr (mem_of_superset near all))
  obtain ⟨y,hy,away⟩ := out
  obtain ⟨B,hb,contains⟩ := X.property.covers y
  have ne : B ≠ A := fun h => away (h ▸ contains)
  have contact : x ∈ A ∩ B := ⟨face_subset' f hx,star y hy B hb contains⟩
  rcases X.property.faceToFace A ha B hb ne.symm with none|faces
  · exact (notMem_empty x (none ▸ contact)).elim
  · exact ⟨B,hb,ne,contact,faces⟩

#print axioms face_point_neighbor
end Census.Geometry.Recovery
