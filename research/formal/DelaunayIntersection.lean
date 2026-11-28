import FaceReality
import AmbientCompact
import Mathlib.Data.Real.Sqrt

/-! Exposed intersections of hyperbolic Delaunay cells in the Klein model.
All sites are ordinary real points. No arithmetic lattice is assumed. -/
namespace Census.Delaunay
open Set Geometry Projective SiteSolids

noncomputable def den (y : Point) := Real.sqrt (1 - 7*y.val.dot y.val)
theorem denPos (y : Point) : 0 < den y := Real.sqrt_pos.mpr (sub_pos.mpr y.property)
noncomputable def cost (c y : Point) := (1-7*c.val.dot y.val)/den y
theorem costPos (c y : Point) : 0 < cost c y := by
  apply div_pos _ (denPos _)
  have a := c.property
  have b := y.property
  unfold V.dot at *
  nlinarith only [a,b,sq_nonneg (c.val.x-y.val.x),sq_nonneg (c.val.y-y.val.y),
    sq_nonneg (c.val.z-y.val.z)]
theorem distance (c y : Point) : coshSq c y = cost c y ^ 2 / (1-7*c.val.dot c.val) := by
  unfold coshSq cost den
  rw [div_pow,Real.sq_sqrt (sub_pos.mpr y.property).le,div_div]
  ring
theorem compare (c y z : Point) : coshSq c y ≤ coshSq c z ↔ cost c y ≤ cost c z := by
  rw [distance,distance,div_le_div_iff_of_pos_right (sub_pos.mpr c.property)]
  exact sq_le_sq₀ (costPos _ _).le (costPos _ _).le

def nearest (S : Set Point) (c : Point) := {y ∈ S | ∀ z ∈ S, coshSq c y ≤ coshSq c z}
structure Sphere (S : Set Point) where
  center : Point
  sample : Point
  best : sample ∈ nearest S center

variable {S : Set Point}
namespace Sphere
def vertices (c : Sphere S) := nearest S c.center
def tile (c : Sphere S) := hull c.vertices
noncomputable def level (c : Sphere S) := cost c.center c.sample
theorem levelPos (c : Sphere S) : 0 < c.level := costPos _ _
theorem bound (c : Sphere S) {x : Point} (h : x ∈ S) : c.level ≤ cost c.center x :=
  (compare _ _ _).mp (c.best.2 x h)
theorem vertex (c : Sphere S) {x : Point} (h : x ∈ S) : x ∈ c.vertices ↔ cost c.center x = c.level := by
  refine ⟨fun e => le_antisymm ((compare _ _ _).mp (e.2 _ c.best.1)) (c.bound h),?_⟩
  exact fun eq => ⟨h,fun z hz => (compare _ _ _).mpr (eq ▸ c.bound hz)⟩

noncomputable def plane (c : Sphere S) : R4 :=
  four (-7*c.center.val.x) (-7*c.center.val.y) (-7*c.center.val.z) 1
theorem planeValue (c : Sphere S) (x : Point) :
    linear c.plane (hom x.val) = cost c.center x * den x := by
  unfold cost
  rw [div_mul_cancel₀ _ (denPos _).ne']
  simp [plane,linear,hom,four,Fin.sum_univ_four,V.dot]
  ring

noncomputable def cut (c d : Sphere S) : R4 := fun i => d.level*c.plane i-c.level*d.plane i
theorem cutValue (c d : Sphere S) (x : Point) :
    linear (c.cut d) (hom x.val) =
      (d.level*cost c.center x-c.level*cost d.center x)*den x := by
  have eq (p : R4) : linear (c.cut d) p = d.level*linear c.plane p-c.level*linear d.plane p := by
    simp [linear,cut,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  rw [eq,planeValue,planeValue]; ring
theorem swap (c d : Sphere S) (x : Point) : linear (d.cut c) (hom x.val) = -linear (c.cut d) (hom x.val) := by
  rw [cutValue,cutValue]; ring
theorem sign (c d : Sphere S) {y : Point} (hy : y ∈ c.vertices) :
    linear (c.cut d) (hom y.val) ≤ 0 ∧ (linear (c.cut d) (hom y.val) = 0 ↔ y ∈ d.vertices) := by
  rw [cutValue,(c.vertex hy.1).mp hy,mul_comm d.level c.level,← mul_sub]
  constructor
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c.levelPos.le (sub_nonpos.mpr (d.bound hy.1))) (denPos _).le
  · rw [d.vertex hy.1,mul_eq_zero,mul_eq_zero]
    simp only [(denPos y).ne',c.levelPos.ne',false_or,or_false,sub_eq_zero]
    exact eq_comm
theorem upper (c d : Sphere S) {x : Point} (hx : x ∈ c.tile) :
    linear (c.cut d) (hom x.val) ≤ 0 := hx _ (fun _ hy => (c.sign d hy).1)
theorem zeroAt (c d : Sphere S) {x : Point} (hx : x ∈ c.tile ∩ d.tile) :
    linear (c.cut d) (hom x.val) = 0 := by
  have lo := d.upper c hx.2
  rw [swap] at lo
  exact le_antisymm (c.upper d hx.1) (neg_nonpos.mp lo)
theorem cutHull (c d : Sphere S) (fin : c.vertices.Finite) {x : Point}
    (hx : x ∈ c.tile) (h : linear (c.cut d) (hom x.val) = 0) :
    x ∈ hull (c.vertices ∩ d.vertices) := by
  intro a ha
  apply exposed_vertices c.vertices fin (c.cut d) (fun _ hy => (c.sign d hy).1) hx h a
  rintro y ⟨yc,zero⟩
  exact ha y ⟨yc,(c.sign d yc).2.mp zero⟩

theorem intersection (c d : Sphere S) (fin : c.vertices.Finite) :
    c.tile ∩ d.tile = hull (c.vertices ∩ d.vertices) := by
  ext x; constructor
  · intro hx; exact c.cutHull d fin hx.1 (c.zeroAt d hx)
  · intro hx
    exact ⟨fun l hl => hx l (fun y hy => hl y hy.1),fun l hl => hx l (fun y hy => hl y hy.2)⟩

theorem sharedVertex (c d : Sphere S) (fin : c.vertices.Finite) (meet : (c.tile ∩ d.tile).Nonempty) :
    (c.vertices ∩ d.vertices).Nonempty := by
  obtain ⟨x,hx⟩ := meet
  rw [intersection c d fin] at hx
  by_contra no
  have bad := hx (four 0 0 0 1) (fun y hy => (no ⟨y,hy⟩).elim)
  have impossible : (1:ℝ) ≤ 0 := by simpa [linear,four,hom,Fin.sum_univ_four] using bad
  exact (by norm_num : ¬(1:ℝ) ≤ 0) impossible

def Spans (A : Cell) := ∀ l : R4, (∀ x ∈ A, linear l (hom x.val) = 0) → ∀ x : Point, linear l (hom x.val) = 0

theorem faceOf (c d : Sphere S) (fin : c.vertices.Finite) (full : Spans c.tile)
    (ne : c.tile ≠ d.tile) (meet : (c.tile ∩ d.tile).Nonempty) : face c.tile (c.tile ∩ d.tile) := by
  let l := c.cut d
  have sectionAt {x : Point} (hx : x ∈ c.tile) (eq : linear l (hom x.val) = 0) : x ∈ d.tile :=
    fun a ha => c.cutHull d fin hx eq a (fun y hy => ha y hy.2)
  refine ⟨meet,?_,⟨V.mk (l 0) (l 1) (l 2),-(l 3),?_,?_⟩⟩
  · intro whole
    have sub : c.tile ⊆ d.tile := by rw [← whole]; exact inter_subset_right
    have all := full l (fun x hx => c.zeroAt d ⟨hx,sub hx⟩)
    apply ne; apply Subset.antisymm sub
    intro x hx a ha
    apply hx a
    intro y hy
    have eq : linear (d.cut c) (hom y.val) = 0 := (c.swap d y).trans (neg_eq_zero.mpr (all y))
    exact ha y ((d.sign c hy).2.mp eq)
  · intro x hx
    have a : linear l (hom x.val) ≤ 0 := c.upper d hx
    rw [affineLinear] at a; linarith
  · ext x; constructor
    · intro hx; have a : linear l (hom x.val) = 0 := c.zeroAt d hx
      rw [affineLinear] at a; exact ⟨hx.1,by linarith⟩
    · rintro ⟨hx,eq⟩; exact ⟨hx,sectionAt hx (by rw [affineLinear];linarith)⟩

theorem self_min (s y : Point) : coshSq s s ≤ coshSq s y := by
  rw [selfCosh]
  linarith only [coordinateBound s y,sq_nonneg (s.val.x-y.val.x),
    sq_nonneg (s.val.y-y.val.y),sq_nonneg (s.val.z-y.val.z)]

theorem self_eq {s y : Point} (h : coshSq s y ≤ coshSq s s) : y = s := by
  rw [selfCosh] at h
  have b := coordinateBound s y
  have en (a b c : ℝ) (sum : a^2+b^2+c^2 ≤ 0) : a=0 ∧ b=0 ∧ c=0 := by
    exact ⟨by nlinarith [sq_nonneg b,sq_nonneg c],by nlinarith [sq_nonneg a,sq_nonneg c],
      by nlinarith [sq_nonneg a,sq_nonneg b]⟩
  obtain ⟨u,v,w⟩ := en _ _ _ (show (s.val.x-y.val.x)^2+(s.val.y-y.val.y)^2+(s.val.z-y.val.z)^2 ≤ 0 by linarith)
  apply flat_inj; exact Prod.ext (sub_eq_zero.mp u).symm (Prod.ext (sub_eq_zero.mp v).symm (sub_eq_zero.mp w).symm)

theorem site_mem_tile_iff (c : Sphere S) (fin : c.vertices.Finite) {s : Point} (hs : s ∈ S) :
    s ∈ c.tile ↔ s ∈ c.vertices := by
  constructor
  · intro hc
    let d : Sphere S := ⟨s,s,hs,fun y _ => self_min s y⟩
    have hd : s ∈ d.tile := fun l hl => hl _ d.best
    obtain ⟨y,hy,h⟩ := c.sharedVertex d fin ⟨s,hc,hd⟩
    have e : y=s := self_eq (h.2 _ hs)
    exact e ▸ hy
  · intro h l hl; exact hl s h

#print axioms site_mem_tile_iff

#print axioms intersection
#print axioms sharedVertex
#print axioms faceOf
end Sphere
end Census.Delaunay
