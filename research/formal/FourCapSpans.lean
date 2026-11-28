import DelaunaySpans
import FourCapDevelopment
import FourCapPrimal
namespace Census.FourCap
open Geometry Projective Set FourCapPrimal Delaunay.Sphere
theorem sphereSpans (g : system.G) (f : Fin 56) : Spans (g.val '' actualCell f) := by
  have base : Spans (actualCell f) :=
    placementSpans (placementSpans (modelSpans _) (physical.motions f)) invertValid
  let preserves := fun k : Equiv.Perm Point => ∀ U, Spans U → Spans (k '' U)
  have comp {a b : Equiv.Perm Point} (ha : preserves a) (hb : preserves b) : preserves (a*b) := by
    intro U full
    simpa only [Set.image_image,Equiv.Perm.mul_apply,Function.comp_def] using ha _ (hb _ full)
  obtain ⟨g,hg⟩ := g
  suffices p : preserves g ∧ preserves g⁻¹ from p.1 _ base
  induction hg using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    have both : preserves (system.perm i) := fun _ full => placementSpans full (mirrorPlacement_valid i)
    have invol : (system.perm i)⁻¹ = system.perm i := by
      apply Equiv.ext; intro x
      exact (system.perm i).injective ((system.perm i).apply_symm_apply x |>.trans (mirror_involutive i x).symm)
    exact ⟨both,invol ▸ both⟩
  | one =>
    have id : preserves 1 := by intro U full; simpa using full
    exact ⟨id,by simpa using id⟩
  | mul a b _ _ ha hb => exact ⟨comp ha.1 hb.1,by rw [mul_inv_rev]; exact comp hb.2 ha.2⟩
  | inv a _ ha => exact ⟨ha.2,by simpa using ha.1⟩
#print axioms sphereSpans
end Census.FourCap
