import GeometricFacetNeighborhood
import GeometricMotionFaces
import UniversalCoarseCoverage

/-! Maximality is among proper exposed faces of one cell. Local
finiteness and the finite-face argument provide a neighbor containing
the whole maximal face, including its boundary. -/
namespace Census.Geometry.Recovery
open Set UniversalSite

def MaximalFace (A F : Cell) : Prop :=
  face A F ∧ ∀ H : Cell, face A H → F ⊆ H → F = H

theorem cells_meeting (X : Tiling) {A : Cell} (ha : A ∈ X.val) :
    {B | B ∈ X.val ∧ (A ∩ B).Nonempty}.Finite := by
  obtain ⟨R,bound⟩ := ((compactCell X ha).image (continuousCosh origin)).bddAbove
  apply (X.property.locallyFinite R).subset
  rintro B ⟨hb,x,ax,bx⟩
  exact ⟨hb,x,bx,bound ⟨x,ax,rfl⟩⟩

private theorem native_mid (k : Kind) {u v : Point} (hu : u ∈ solid k) (hv : v ∈ solid k) :
    mid u v ∈ solid k := by
  intro n b ok
  have line : n.dot (mid u v).val=(n.dot u.val+n.dot v.val)/2 := by unfold mid V.dot; ring
  rw [line]
  linarith [hu n b ok,hv n b ok]

private theorem native_face_mid {k : Kind} {F : Cell} (f : face (solid k) F)
    (u : Point) (hu : u∈F) (v : Point) (hv : v∈F) : mid u v ∈ F := by
  obtain ⟨_,_,n,b,_,cut⟩ := f
  rw [cut] at hu hv ⊢
  have line : n.dot (mid u v).val=(n.dot u.val+n.dot v.val)/2 := by unfold mid V.dot; ring
  exact ⟨native_mid k hu.1 hv.1,by rw [line,hu.2,hv.2]; ring⟩

/-- A single adjacent cell contains each entire proper exposed face.
For nonmaximal faces several such neighbors are possible. -/
theorem face_neighbor (X : Tiling) {A F : Cell} (ha : A ∈ X.val) (f : face A F) :
    ∃ B ∈ X.val, B ≠ A ∧ F ⊆ A ∩ B ∧ face A (A ∩ B) ∧ face B (A ∩ B) := by
  classical
  obtain ⟨k,g,copy⟩ := X.property.models A ha
  let back (E : Cell) := g.toEquiv.symm '' E
  have pull {H : Cell} (h : face A H) : face (solid k) (back H) := by
    have p := MetricHalfspace.face_image g.inv h
    change face (g.toEquiv.symm '' A) (back H) at p
    rwa [copy,g.toEquiv.symm_image_image] at p
  have fback := pull f
  let others := (cells_meeting X ha).toFinset.filter (fun B => B≠A)
  let pool := others.image (fun B => back (A ∩ B))
  have faces {B : Cell} (m : B∈others) : B∈X.val ∧ B≠A ∧ face A (A ∩ B) ∧ face B (A ∩ B) := by
    obtain ⟨c,ne⟩ := Finset.mem_filter.mp m
    obtain ⟨hb,contact⟩ := (cells_meeting X ha).mem_toFinset.mp c
    exact ⟨hb,ne,(X.property.faceToFace A ha B hb ne.symm).resolve_left contact.ne_empty⟩
  have expo (D : Cell) (h : D∈pool) : face (solid k) D := by
    obtain ⟨B,mem,rfl⟩ := Finset.mem_image.mp h
    exact pull (faces mem).2.2.1
  have cover (u : Point) (mem : u ∈ back F) : ∃ D∈pool, u∈D := by
    obtain ⟨x,hx,rfl⟩ := mem
    obtain ⟨B,hb,ne,h,_,_⟩ := face_point_neighbor X ha f hx
    have m : B∈others := Finset.mem_filter.mpr ⟨(cells_meeting X ha).mem_toFinset.mpr ⟨hb,x,h⟩,ne⟩
    exact ⟨_,Finset.mem_image.mpr ⟨B,m,rfl⟩,mem_image_of_mem _ h⟩
  have sub : back F ⊆ solid k := by
    obtain ⟨_,_,n,b,support,cut⟩ := fback
    rw [cut]
    exact fun _ h => h.1
  obtain ⟨D,mem,le⟩ := finite_face_cover pool fback.1 sub (native_face_mid fback) expo cover
  obtain ⟨B,m,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨hb,ne,fac⟩ := faces m
  refine ⟨B,hb,ne,?_,fac⟩
  intro x hx
  have here := le (mem_image_of_mem g.toEquiv.symm hx)
  obtain ⟨y,hy,eq⟩ := here
  exact g.toEquiv.symm.injective eq ▸ hy

theorem maximal_face_neighbor (X : Tiling) {A F : Cell} (ha : A∈X.val) (f : MaximalFace A F) :
    ∃ B ∈ X.val, B ≠ A ∧ A ∩ B = F ∧ face B F := by
  obtain ⟨B,hb,ne,sub,fa,fb⟩ := face_neighbor X ha f.1
  have same := f.2 _ fa sub
  exact ⟨B,hb,ne,same.symm,same.symm ▸ fb⟩

#print axioms face_neighbor
#print axioms maximal_face_neighbor
end Census.Geometry.Recovery
