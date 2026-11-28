import GeometricFacetUniqueness

/-! The opposite cell lies on the far side of every supporting plane
of the chosen facet. Exchanging cells is an involution on physical
cell–facet incidences and commutes with ambient congruences whenever
the two incidences are presented in the source and target. -/
namespace Census.Geometry.Recovery
open Set

structure FacetIncidence (X : Tiling) where
  cell : Cell
  facet : Cell
  member : cell ∈ X.val
  exposed : face cell facet
  codim : codimensionOne facet

namespace FacetIncidence
variable {X Y : Tiling}

def Adjacent (s : FacetIncidence X) (B : Cell) : Prop :=
  B ∈ X.val ∧ B ≠ s.cell ∧ s.cell ∩ B = s.facet ∧ face B s.facet

private theorem sole (s : FacetIncidence X) : ∃! B, s.Adjacent B :=
  unique_facet_neighbor X s.member s.exposed s.codim

noncomputable def opposite (s : FacetIncidence X) : FacetIncidence X where
  cell := s.sole.choose
  facet := s.facet
  member := s.sole.choose_spec.1.1
  exposed := s.sole.choose_spec.1.2.2.2
  codim := s.codim

theorem incident (s : FacetIncidence X) : s.Adjacent s.opposite.cell := s.sole.choose_spec.1

@[ext] theorem ext {s t : FacetIncidence X} (A : s.cell=t.cell) (F : s.facet=t.facet) : s=t := by
  cases s; cases t; congr

theorem involution (s : FacetIncidence X) : s.opposite.opposite=s := by
  refine ext (s := s.opposite.opposite) (t := s) ?_ rfl
  apply s.opposite.sole.unique s.opposite.incident
  exact ⟨s.member,s.incident.2.1.symm,(inter_comm ..).trans s.incident.2.2.1,s.exposed⟩

theorem congruent (g : Motion) (m : maps g X.val Y.val)
    {s : FacetIncidence X} {t : FacetIncidence Y}
    (cells : g.toEquiv '' s.cell = t.cell) (faces : g.toEquiv '' s.facet = t.facet) :
    g.toEquiv '' s.opposite.cell=t.opposite.cell := by
  apply t.sole.unique _ t.incident
  have n := s.incident
  refine ⟨(m _).mp n.1,fun h => n.2.1 (Set.image_injective.mpr g.toEquiv.injective (h.trans cells.symm)),?_,?_⟩
  · rw [← cells,← faces,← Set.image_inter g.toEquiv.injective,n.2.2.1]
  · rw [← faces]
    exact MetricHalfspace.face_image g n.2.2.2

theorem far_side (s : FacetIncidence X) {n : V} {b : ℝ}
    (upper : ∀ x ∈ s.cell, n.dot x.val ≤ b)
    (cut : s.facet = {x | x∈s.cell ∧ n.dot x.val=b}) :
    ∀ y ∈ s.opposite.cell, b ≤ n.dot y.val := by
  let A := s.cell
  let B := s.opposite.cell
  let F := s.facet
  have same : A ∩ B = F := s.incident.2.2.1
  have fa : face A (A ∩ B) := same ▸ s.exposed
  have fb : face B (A ∩ B) := same ▸ s.opposite.exposed
  have sub : F ⊆ A ∩ B := same.ge
  have ag := face_geometry s.codim sub fa
  have bg := face_geometry s.codim sub fb
  obtain ⟨x,hx⟩ := (cell_convex X s.member).interior_nonempty_iff_affineSpan_eq_top.mpr ag.2
  have ni := (cell_convex X s.opposite.member).interior_nonempty_iff_affineSpan_eq_top.mpr bg.2
  let L := dotMap n
  have strict : L x < b := by
    obtain ⟨u,hu,rfl⟩ := interior_subset hx
    exact lt_of_le_of_ne (upper u hu) (fun eq =>
      face_not_interior s.exposed (cut ▸ ⟨hu,eq⟩) (interior_image_pull hx))
  have eq := span_eq_plane s.codim L b (fun t h => (show t∈{y | y∈s.cell ∧ n.dot y.val=b} from cut ▸ h).2) ⟨x,strict.ne⟩
  have side : interior (flat '' B) ⊆ {t | b≤L t} := by
    intro y hy
    change b ≤ L y
    apply le_of_not_gt
    intro bad
    obtain ⟨t,ht,mem⟩ := segment_meets_facet_plane X s.member s.opposite.member s.codim sub fa hx hy
    have val := (in_plane L b t).mp (eq ▸ mem)
    have lt := (convex_halfSpace_lt L.isLinear b).segment_subset strict bad ht
    exact (show L t < b from lt).ne val
  have cont : Continuous L := L.continuous_of_finiteDimensional
  have closed := closure_minimal side (isClosed_le continuous_const cont)
  rw [(cell_convex X s.opposite.member).closure_interior_eq_closure_of_nonempty_interior ni] at closed
  exact fun y hy => closed (subset_closure (mem_image_of_mem flat hy))

#print axioms far_side
#print axioms involution
#print axioms congruent
end FacetIncidence
end Census.Geometry.Recovery
