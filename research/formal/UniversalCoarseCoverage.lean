import UniversalSiteCorners
import RegisterMarkedFaces
import AmbientCompact
import ChamberNearestKlein

/-! Transfer of global coverage and bounded-ball local finiteness from the
developed flags to actual model copies. A separate finite convexity lemma
reduces coarse intersections to a pointwise common exposed-face check. -/
namespace Census.UniversalSite
open Geometry Set Projective RegisterGauge RegisterMarks EndpointRegister EndpointContinuation FlagDevelopment.Models
variable {p : Problem} {e : Nat} (hp : p ∈ suppliedTables) (a : Accepted p e) {q : Fin p.n}

theorem covers (dev : Develops hp a q) (x : Point) : ∃ C ∈ family hp a q, x ∈ C := by
  obtain ⟨_,_,_,_,all⟩ := dev
  obtain ⟨u,h⟩ := all x
  exact ⟨_,⟨u,rfl⟩,inside hp a u h⟩

theorem bounded (dev : Develops hp a q) (R : ℝ) :
    {C | C ∈ family hp a q ∧ ∃ x ∈ C, coshSq origin x ≤ R}.Finite := by
  obtain ⟨_,_,_,lf,_⟩ := dev
  have fin := lf.finite_nonempty_inter_compact (ChamberNearest.Klein.compactCoshSublevel origin R)
  refine (fin.image (owner hp a)).subset ?_
  rintro C ⟨⟨u,rfl⟩,x,hx,limit⟩
  obtain ⟨w,nw,mem⟩ := assemble_owner hp a u hx
  exact ⟨finish u w,⟨x,mem,limit⟩,hold_word hp a u w nw⟩

noncomputable def mid (x y : Point) : Point :=
  ⟨⟨(x.val.x+y.val.x)/2,(x.val.y+y.val.y)/2,(x.val.z+y.val.z)/2⟩,by
    have a := x.property
    have b := y.property
    simp only [V.dot] at a b ⊢
    nlinarith [sq_nonneg (x.val.x-y.val.x),sq_nonneg (x.val.y-y.val.y),sq_nonneg (x.val.z-y.val.z)]⟩

private theorem dot_mid (n : V) (x y : Point) :
    n.dot (mid x y).val = (n.dot x.val+n.dot y.val)/2 := by simp only [mid,V.dot]; ring

private theorem hull_mid (S : Set Point) {x y : Point} (hx : x∈hull S) (hy : y∈hull S) :
    mid x y ∈ hull S := by
  intro l h
  have a := hx l h
  have b := hy l h
  rw [affineLinear,dot_mid]
  rw [affineLinear] at a b
  linarith

theorem owner_mid (u : (system hp a).Lift q) {x y : Point}
    (hx : x∈owner hp a u) (hy : y∈owner hp a u) : mid x y ∈ owner hp a u := by
  have representation : ∃ S, owner hp a u = hull S := by
    unfold owner OneCap.Physical.markedCell OneCap.Physical.rootCell
    rw [SiteSolids.cellHull]
    exact ⟨_,(ranked hp a).frameHull u _⟩
  obtain ⟨S,eq⟩ := representation
  rw [eq] at hx hy ⊢
  exact hull_mid S hx hy

private theorem endpoints_of_mid_face {A F : Cell} (hf : face A F) {x y : Point}
    (hx : x∈A) (hy : y∈A) (h : mid x y∈F) : x∈F ∧ y∈F := by
  obtain ⟨_,_,n,b,upper,cut⟩ := hf
  rw [cut] at h ⊢
  have line := h.2
  rw [dot_mid] at line
  exact ⟨⟨hx,by linarith [upper x hx,upper y hy]⟩,⟨hy,by linarith [upper x hx,upper y hy]⟩⟩

/-- A midpoint-closed subset of a convex polyhedron covered by finitely
many exposed faces lies in one of the covering faces. -/
theorem finite_face_cover {A C : Cell} (s : Finset Cell) (inh : C.Nonempty) (sub : C⊆A)
    (closed : ∀ x∈C, ∀ y∈C, mid x y∈C) (faces : ∀ F∈s, face A F)
    (cover : ∀ x∈C, ∃ F∈s, x∈F) : ∃ F∈s, C⊆F := by
  classical
  by_contra none
  have excluded (F) (h : F∈s) : ∃ y∈C, y∉F := by
    by_contra! bad
    exact none ⟨F,h,bad⟩
  have avoid (t : Finset Cell) : t⊆s → ∃ x∈C, ∀ F∈t, x∉F := by
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨inh.choose,inh.choose_spec,by simp⟩
    | @insert F t _ ih =>
      intro st
      have fs := st (Finset.mem_insert_self F t)
      obtain ⟨x,hx,miss⟩ := ih (fun _ h => st (Finset.mem_insert_of_mem h))
      obtain ⟨y,hy,out⟩ := excluded F fs
      refine ⟨_,closed x hx y hy,?_⟩
      intro Z hz inside
      have pair := endpoints_of_mid_face (faces Z (st hz)) (sub hx) (sub hy) inside
      rcases Finset.mem_insert.mp hz with rfl|old
      · exact out pair.2
      · exact miss _ old pair.1
  obtain ⟨x,hx,miss⟩ := avoid s (fun _ h => h)
  obtain ⟨F,hF,mem⟩ := cover x hx
  exact miss _ hF mem

#print axioms covers
#print axioms bounded
#print axioms finite_face_cover
end Census.UniversalSite
