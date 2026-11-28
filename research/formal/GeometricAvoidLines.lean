import GeometricMaterialHull

/-! An open convex set in three-dimensional Klein coordinates stays
preconnected after removing finitely many lines through a prescribed
point. The polygonal path has at most two segments. -/
namespace Census.Geometry.Recovery.Machine
open Set

def rayLine (o y : Triple) := affineSpan ℝ ({o,y} : Set Triple)
private def through (a b c : Triple) := affineSpan ℝ ({a,b,c} : Set Triple)
private theorem proper_three (a b c : Triple) : through a b c ≠ ⊤ := by
  let p : Fin 3 → Triple := Fin.cases a (Fin.cases b (fun _ => c))
  have range : Set.range p={a,b,c} := by
    ext x; constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (h|h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
  have dim := finrank_vectorSpan_range_le ℝ p (n:=2) (by decide)
  rw [range,←direction_affineSpan] at dim
  intro top
  change Module.finrank ℝ (through a b c).direction ≤ 2 at dim
  rw [top,AffineSubspace.direction_top,finrank_top] at dim
  norm_num [Triple,Module.finrank_prod] at dim

private theorem avoid_planes (s : Finset (AffineSubspace ℝ Triple)) (proper : ∀ H∈s,H≠⊤)
    {U : Set Triple} (openU : IsOpen U) (inh : U.Nonempty) : ∃ z∈U, ∀ H∈s,z∉H := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact ⟨inh.choose,inh.choose_spec,by simp⟩
  | @insert H s n ih =>
    have p := proper H (Finset.mem_insert_self ..)
    have exist : (U ∩ (H : Set Triple)ᶜ).Nonempty := by
      by_contra! empty
      have sub : U ⊆ H := by
        intro u hu
        by_contra no
        exact (show u∈(∅ : Set Triple) from empty ▸ (show u∈U ∩ (H : Set Triple)ᶜ from ⟨hu,no⟩)).elim
      have inc := affineSpan_le_of_subset_coe sub
      rw [openU.affineSpan_eq_top inh] at inc
      exact p (top_unique inc)
    have closed : IsClosed (H : Set Triple) := H.closed_of_finiteDimensional
    obtain ⟨z,uz,miss⟩ := ih (fun G h => proper G (Finset.mem_insert_of_mem h))
      (openU.inter closed.isOpen_compl) exist
    refine ⟨z,uz.1,?_⟩
    intro G h; rcases Finset.mem_insert.mp h with rfl|s
    · exact uz.2
    · exact miss _ s

def safe (o : Triple) (rays : Finset Triple) (U : Set Triple) := {x ∈ U | ∀ y∈rays,x∉rayLine o y}

theorem exists_safe (o : Triple) (s : Finset Triple) {U : Set Triple} (op : IsOpen U) (inh : U.Nonempty) :
    (safe o s U).Nonempty := by
  classical
  let S := s.image (fun y => through o y y)
  obtain ⟨z,mem,out⟩ := avoid_planes S (by rintro _ h; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h; exact proper_three _ _ _) op inh
  refine ⟨z,mem,fun y hy on => out _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩) ?_⟩
  exact affineSpan_mono ℝ (by simp) on

theorem safe_preconnected (o : Triple) (s : Finset Triple) {U : Set Triple} (op : IsOpen U) (conv : Convex ℝ U) :
    IsPreconnected (safe o s U) := by
  classical
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let P (a : Triple) := s.image (fun t => through o t a)
  obtain ⟨z,hz,no⟩ := avoid_planes (P x ∪ P y) (by
    intro H h; rcases Finset.mem_union.mp h with h|h <;> obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h <;> exact proper_three _ _ _) op ⟨x,hx.1⟩
  have clean {a : Triple} (ha : a ∈ safe o s U) (avoid : ∀ t∈s,z∉through o t a) :
      segment ℝ a z ⊆ safe o s U := by
    intro v hv
    refine ⟨conv.segment_subset ha.1 hz hv,?_⟩
    intro t ht on
    have inPlane : v∈through o t a := affineSpan_mono ℝ (by simp [subset_def]) on
    have aIn : a∈through o t a := mem_affineSpan _ (by simp)
    rw [segment_eq_image_lineMap] at hv
    obtain ⟨r,_,rfl⟩ := hv
    by_cases zero : r=0
    · subst r; exact ha.2 t ht (by simpa using on)
    · apply avoid t ht
      have inc := (through o t a).smul_vsub_vadd_mem r⁻¹ inPlane aIn aIn
      simpa only [AffineMap.lineMap_vsub_left,inv_smul_smul₀ zero,vsub_vadd] using inc
  let p := segment ℝ x z
  let q := segment ℝ y z
  have first : p ⊆ safe o s U := clean hx (fun t ht => no _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩)))
  have last : q ⊆ safe o s U := clean hy (fun t ht => no _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩)))
  exact ⟨p∪q,union_subset first last,Or.inl (left_mem_segment ..),Or.inr (left_mem_segment ..),
    IsPreconnected.union z (right_mem_segment ..) (right_mem_segment ..)
      (convex_segment x z).isPreconnected (convex_segment y z).isPreconnected⟩

#print axioms safe_preconnected
end Census.Geometry.Recovery.Machine
