import GeometricFacetConvex

namespace Census.Geometry.Recovery
open Set
abbrev chartSpan (F : Cell) := affineSpan ℝ (flat '' F)
def codimensionOne (F : Cell) := IsCoatom (chartSpan F)

def dotMap (n : V) : Triple →ₗ[ℝ] ℝ where
  toFun p := n.dot (vec p)
  map_add' x y := by dsimp [vec,V.dot]; ring
  map_smul' a x := by dsimp [vec,V.dot]; ring

def plane (f : Triple →ₗ[ℝ] ℝ) (b : ℝ) : AffineSubspace ℝ Triple :=
  (affineSpan ℝ ({b} : Set ℝ)).comap f.toAffineMap

@[simp] theorem in_plane (f : Triple →ₗ[ℝ] ℝ) (b : ℝ) (x : Triple) :
    x ∈ plane f b ↔ f x = b := by simp [plane,AffineSubspace.mem_comap]

theorem span_eq_plane {F : Cell} (cod : codimensionOne F)
    (f : Triple →ₗ[ℝ] ℝ) (b : ℝ) (has : ∀ x ∈ F, f (flat x) = b)
    (proper : ∃ t, f t ≠ b) : chartSpan F = plane f b := by
  have sub : chartSpan F ≤ plane f b := by
    apply affineSpan_le_of_subset_coe
    rintro _ ⟨x,hx,rfl⟩
    exact (in_plane ..).mpr (has x hx)
  have nt : plane f b ≠ ⊤ := by
    rintro eq
    obtain ⟨x,n⟩ := proper
    apply n
    apply (in_plane ..).mp
    rw [eq]; trivial
  exact ((cod.le_iff_eq nt).mp sub).symm

theorem face_geometry {A F G : Cell} (cod : codimensionOne F)
    (fg : F ⊆ G) (faceG : face A G) :
    G = {x | x ∈ A ∧ flat x ∈ chartSpan F} ∧ chartSpan A = ⊤ := by
  obtain ⟨_,proper,n,b,_,cut⟩ := faceG
  obtain ⟨x,hx,off⟩ : ∃ x∈A, n.dot x.val ≠ b := by
    by_contra! bad
    apply proper
    rw [cut]; exact Subset.antisymm (fun _ h => h.1) (fun x h => ⟨h,bad x h⟩)
  have eq := span_eq_plane cod (dotMap n) b (by
    intro x hx
    have h := fg hx; rw [cut] at h; exact h.2) ⟨flat x,off⟩
  have gs : G ⊆ A := by rw [cut]; exact fun _ h => h.1
  constructor
  · rw [cut,eq]
    ext x; exact and_congr_right (fun _ => (in_plane (dotMap n) b (flat x)).symm)
  · have sub : chartSpan F ≤ chartSpan A :=
      affineSpan_mono ℝ (image_mono (fg.trans gs))
    apply (cod.le_iff.mp sub).resolve_right
    intro bad
    have mem := mem_affineSpan ℝ (mem_image_of_mem flat hx)
    rw [show affineSpan ℝ (flat '' A)=plane (dotMap n) b from bad.trans eq] at mem
    exact off ((in_plane ..).mp mem)

theorem maximal_of_codimension {A F : Cell} (f : face A F) (cod : codimensionOne F) :
    MaximalFace A F := by
  refine ⟨f,fun G g fg => ?_⟩
  exact (face_geometry cod (Subset.rfl) f).1.trans (face_geometry cod fg g).1.symm

theorem interior_image_pull {A : Cell} {x : Point} (h : flat x ∈ interior (flat '' A)) :
    x ∈ interior A := by
  have inside := (isOpen_interior.preimage flatContinuous).mem_nhds h
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset inside
  intro y hy
  obtain ⟨z,hz,eq⟩ := interior_subset hy
  exact flat_inj eq ▸ hz

#print axioms maximal_of_codimension
end Census.Geometry.Recovery
