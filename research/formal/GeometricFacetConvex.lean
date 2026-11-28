import GeometricFacetExistence
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Ambient metric congruences carry model solids to Euclidean-convex
sets in the Klein chart. This is proved for arbitrary motions by exact
transport of real supporting halfspaces. -/
namespace Census.Geometry.Recovery
open Set
theorem copy_convex {A : Cell} {k : Kind} {g : Motion} (copy : modelCopy A k g) :
    Convex ℝ (flat '' A) := by
  rw [copy]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ a b ha hb sum
  let w := a • flat (g.toEquiv x) + b • flat (g.toEquiv y)
  have material (p : Point) : flat p ∈ ball := (kleinEquiv p).property
  have inside : w ∈ ball := ballConvex (material _) (material _) ha hb sum
  let z := g.toEquiv.symm (kleinEquiv.symm ⟨w,inside⟩)
  have eq : flat (g.toEquiv z) = w := congrArg (fun p => flat p)
    (g.toEquiv.apply_symm_apply (kleinEquiv.symm ⟨w,inside⟩))
  refine ⟨g.toEquiv z,⟨z,?_,rfl⟩,eq⟩
  intro n limit bound
  have mix {m : V} {c : ℝ} (px : m.dot (g.toEquiv x).val ≤ c)
      (py : m.dot (g.toEquiv y).val ≤ c) : m.dot (g.toEquiv z).val ≤ c := by
    have line : m.dot (g.toEquiv z).val = a*m.dot (g.toEquiv x).val + b*m.dot (g.toEquiv y).val := by
      change m.dot (vec (flat (g.toEquiv z))) = _
      rw [eq]; dsimp [w,flat,vec,xyz,V.dot]; ring
    rw [line]
    calc
      _ ≤ a*c + b*c := add_le_add (mul_le_mul_of_nonneg_left px ha) (mul_le_mul_of_nonneg_left py hb)
      _ = c := by rw [← add_mul,sum,one_mul]
  rcases le_total (n.dot x.val) (n.dot y.val) with h|h
  · obtain ⟨m,c,all,_⟩ := MetricHalfspace.affine_transport g n y
    exact ((all z).mpr (mix ((all x).mp h) ((all y).mp le_rfl))).trans (hy n limit bound)
  · obtain ⟨m,c,all,_⟩ := MetricHalfspace.affine_transport g n x
    exact ((all z).mpr (mix ((all x).mp le_rfl) ((all y).mp h))).trans (hx n limit bound)

theorem cell_convex (X : Tiling) {A : Cell} (ha : A ∈ X.val) : Convex ℝ (flat '' A) := by
  obtain ⟨k,g,copy⟩ := X.property.models A ha
  exact copy_convex copy

#print axioms cell_convex
end Census.Geometry.Recovery
