import RealizationTransfer
import ChamberNearestKlein

namespace Census.RealizationTransfer
open Geometry Set SiteSolids

variable {I D E : Type*} {F : Setup I} [TopologicalSpace E]

/-- Chamber owners are the actual (possibly identified) coarse cells. All
incidence tests are made in the source space of the developing homeomorphism. -/
structure Chambers (W : Frames) (v : F.Valid) (dev : E ≃ₜ Point) (D : Type*) where
  patch : D → Set E
  owner : D → Cell
  owner_mem : ∀ d, owner d ∈ orbit W v
  cover : ∀ x, ∃ d, x ∈ patch d
  finite_at : LocallyFinite patch
  assembles : ∀ A ∈ orbit W v, ∀ x, dev x ∈ A ↔ ∃ d, owner d = A ∧ x ∈ patch d

namespace Chambers
variable {W : Frames} {v : F.Valid} {dev : E ≃ₜ Point} (C : Chambers W v dev D)

include C

theorem contained (d : D) {x} (hx : x ∈ C.patch d) : dev x ∈ C.owner d :=
  (C.assembles _ (C.owner_mem d) x).mpr ⟨d,rfl,hx⟩

theorem covers (x : Point) : ∃ A ∈ orbit W v, x ∈ A := by
  obtain ⟨d,hd⟩ := C.cover (dev.symm x)
  exact ⟨_,C.owner_mem d,by simpa using C.contained d hd⟩

theorem bounded (R : ℝ) :
    {A | A ∈ orbit W v ∧ ∃ x ∈ A, coshSq origin x ≤ R}.Finite := by
  let K := {x : Point | coshSq origin x ≤ R}
  have hK : IsCompact K := ChamberNearest.Klein.compactCoshSublevel origin R
  have hf := C.finite_at.finite_nonempty_inter_compact (hK.image dev.symm.continuous)
  refine (hf.image C.owner).subset ?_
  rintro A ⟨ha,x,hx,hr⟩
  obtain ⟨d,eq,hd⟩ := (C.assembles A ha (dev.symm x)).mp (by simpa using hx)
  exact ⟨d,⟨dev.symm x,hd,⟨x,hr,rfl⟩⟩,eq⟩

/-- Reading only the owners of flags containing the distinguished lifted
vertex suffices to exclude every extraneous coarse cell through the root. -/
theorem root_cells (owners : ∀ d, dev.symm origin ∈ C.patch d → ∃ i, C.owner d = base v i)
    (A : Cell) (ha : A ∈ orbit W v) (hr : origin ∈ A) : ∃ i, A = base v i := by
  obtain ⟨d,eq,hd⟩ := (C.assembles A ha (dev.symm origin)).mp (by simpa using hr)
  exact eq ▸ owners d hd

/-- The remaining overlap test asks for a common translated root in the owners
of intersecting flags. It makes no assertion about the dimension, shape or
supporting hyperplane of an intersection. -/
def SharedVertex : Prop := ∀ d e, (C.patch d ∩ C.patch e).Nonempty →
    ∃ g, W.member g ∧ g.toEquiv origin ∈ C.owner d ∩ C.owner e

theorem faces
    (owners : ∀ d, dev.symm origin ∈ C.patch d → ∃ i, C.owner d = base v i)
    (shared : C.SharedVertex)
    (atRoot : ∀ i j, i ≠ j → face (base v i) (base v i ∩ base v j))
    (transport : ∀ g, W.member g → ∀ A B, face A B → face (g.toEquiv '' A) (g.toEquiv '' B))
    (A : Cell) (ha : A ∈ orbit W v) (B : Cell) (hb : B ∈ orbit W v) (ne : A ≠ B) :
    A ∩ B = ∅ ∨ (face A (A ∩ B) ∧ face B (A ∩ B)) := by
  rcases (A ∩ B).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact Or.inl h
  right
  obtain ⟨d,ed,hd⟩ := (C.assembles A ha (dev.symm x)).mp (by simpa using hx.1)
  obtain ⟨e,ee,he⟩ := (C.assembles B hb (dev.symm x)).mp (by simpa using hx.2)
  obtain ⟨g,hg,ha',hb'⟩ := shared d e ⟨_,hd,he⟩
  rw [ed] at ha'
  rw [ee] at hb'
  have repr (T : Cell) (ht : T ∈ orbit W v) (hroot : g.toEquiv origin ∈ T) :
      ∃ i, g.toEquiv '' base v i = T := by
    have p : origin ∈ g.inv.toEquiv '' T := ⟨_,hroot,g.toEquiv.symm_apply_apply _⟩
    obtain ⟨i,ei⟩ := C.root_cells owners _ (image_mem W v (W.inv hg) ht) p
    exact ⟨i,by rw [← ei]; simp [Motion.inv]⟩
  obtain ⟨i,rfl⟩ := repr A ha ha'
  obtain ⟨j,rfl⟩ := repr B hb hb'
  have ij : i ≠ j := fun h => ne (congrArg (fun n => g.toEquiv '' base v n) h)
  constructor
  · simpa only [Set.image_inter g.toEquiv.injective] using transport g hg _ _ (atRoot i j ij)
  · simpa only [Set.image_inter g.toEquiv.injective,Set.inter_comm (g.toEquiv '' base v j)] using
      transport g hg _ _ (atRoot j i ij.symm)

/-- End-to-end sufficiency for a system of developed flags. The hypotheses refer
to source chamber incidences, placed prototypes, vertex words and projective
frames. The conclusion uses the extensional geometric tiling definition. -/
theorem realizes [Fintype I]
    (fan : F.fan.Certificate) (words : SeedWords W v)
    (counts : ∀ k, Fintype.card {i // F.kind i = k} = inventory k)
    (owners : ∀ d, dev.symm origin ∈ C.patch d → ∃ i, C.owner d = base v i)
    (shared : C.SharedVertex)
    (atRoot : ∀ i j, i ≠ j → face (base v i) (base v i ∩ base v j))
    (transport : ∀ g, W.member g → ∀ A B, face A B → face (g.toEquiv '' A) (g.toEquiv '' B)) :
    Eligible (orbit W v) where
  models := by rintro A ⟨g,_,i,rfl⟩; exact ⟨_,_,orbit_copy v g i⟩
  covers := C.covers
  faceToFace := C.faces owners shared atRoot transport
  locallyFinite := C.bounded
  incidence := fun _ hx => incidence W v fan words (C.root_cells owners) counts hx
  vertexTransitive := transitive W v words

end Chambers
#print axioms Chambers.realizes
#print axioms Chambers.bounded
end Census.RealizationTransfer
