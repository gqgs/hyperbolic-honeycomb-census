import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

namespace Census
open Metric Set
variable {E X : Type*} [MetricSpace E] [MetricSpace X]

/-- A uniform developed metric ball around every source point. Surjectivity
is required only onto that target ball, not onto the entire target. -/
structure UniformBalls (p : E → X) (R : ℝ) : Prop where
  positive : 0 < R
  isometric : ∀ e a b, dist a e < R → dist b e < R → dist (p a) (p b) = dist a b
  fills : ∀ e y, dist y (p e) < R → ∃ z, p z = y ∧ dist z e < R

theorem UniformBalls.uniqueCenter {p : E → X} {R : ℝ} (h : UniformBalls p R)
    {y : X} {e : E} (he : dist (p e) y < R/2) :
    ∃! z, p z = y ∧ dist z e < R/2 := by
  have hr := h.positive
  obtain ⟨z,hz,hd⟩ := h.fills e y (by rw [dist_comm]; linarith)
  have iso := h.isometric e z e hd (by simpa using hr)
  have close : dist z e < R/2 := by rw [← iso,hz,dist_comm]; exact he
  refine ⟨z,⟨hz,close⟩,?_⟩
  rintro z' ⟨hz',hd'⟩
  apply dist_eq_zero.mp
  rw [← h.isometric e z' z (by linarith) hd,hz',hz,dist_self]

theorem UniformBalls.preimageBall {p : E → X} {R : ℝ} (h : UniformBalls p R) (y : X) :
    p ⁻¹' ball y (R/2) = ⋃ (z : {e : E // p e = y}), ball z.val (R/2) := by
  ext e
  constructor
  · intro he
    obtain ⟨z,⟨hz,hd⟩,_⟩ := h.uniqueCenter (show dist (p e) y < R/2 from he)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩, by simpa [mem_ball,dist_comm] using hd⟩
  · intro he
    obtain ⟨z,hd⟩ := mem_iUnion.mp he
    change dist e z.val < R/2 at hd
    change dist (p e) y < R/2
    have hr:=h.positive
    rw [← z.property,h.isometric z.val e z.val (by linarith) (by simpa using hr)]
    exact hd

theorem UniformBalls.fibersSeparated {p : E → X} {R : ℝ} (h : UniformBalls p R)
    {a b : E} (eq : p a = p b) (ne : a ≠ b) : R ≤ dist a b := by
  by_contra! hlt
  have h₀ := h.isometric b a b hlt (by simpa using h.positive)
  rw [eq,dist_self] at h₀
  exact ne (dist_eq_zero.mp h₀.symm)

#print axioms UniformBalls.uniqueCenter
end Census
