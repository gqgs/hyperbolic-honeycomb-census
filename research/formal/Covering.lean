import Geometry
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.LocallyConvex
namespace Census.Geometry

/-- A connected covering of a simply connected, locally path-connected
space with a chosen point upstairs is a single sheet. The hypotheses
avoid the empty covering, which mathlib permits. -/
noncomputable def singleSheet {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace E] [SimplyConnectedSpace X] [LocPathConnectedSpace X]
    (p : E → X) (h : IsCoveringMap p) (e : E) : E ≃ₜ X := by
  let lift := (h.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p e) e rfl).exists
  let s := lift.choose
  have hs := lift.choose_spec.1
  have hr := lift.choose_spec.2
  have sectionEq (x : X) : p (s x) = x := congrFun hr x
  have hs' : (s ∘ p) e = id e := hs
  have right : s ∘ p = id :=
    h.eq_of_comp_eq (s.continuous.comp h.continuous) continuous_id
      (funext fun x => sectionEq (p x)) e hs'
  exact ⟨⟨p,s,fun x => congrFun right x,sectionEq⟩,h.continuous,s.continuous⟩

/-- This concrete target is the same scaled Klein-coordinate region as Point,
with its ordinary Euclidean product topology. -/
abbrev Triple := ℝ × ℝ × ℝ
def ball : Set Triple := {q | 7*(q.1^2 + q.2.1^2 + q.2.2^2) < 1}
def kleinEquiv : Point ≃ ball where
  toFun p := ⟨(p.val.x,p.val.y,p.val.z),by simpa [ball,V.dot,pow_two] using p.property⟩
  invFun q := ⟨⟨q.val.1,q.val.2.1,q.val.2.2⟩,by simpa [ball,V.dot,pow_two] using q.property⟩
  left_inv p := rfl
  right_inv q := rfl

theorem ballOpen : IsOpen ball := by
  apply isOpen_lt _ continuous_const
  fun_prop

theorem ballConvex : Convex ℝ ball := by
  intro x hx y hy a b ha hb hab
  change 7*(x.1^2+x.2.1^2+x.2.2^2)<1 at hx
  change 7*(y.1^2+y.2.1^2+y.2.2^2)<1 at hy
  change 7*((a*x.1+b*y.1)^2+(a*x.2.1+b*y.2.1)^2+(a*x.2.2+b*y.2.2)^2)<1
  have convexSq (u v : ℝ) : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    have e : b=1-a := by linarith
    subst b
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))]
  have limit : a*(7*(x.1^2+x.2.1^2+x.2.2^2))+b*(7*(y.1^2+y.2.1^2+y.2.2^2))<1 := by
    by_cases h : a=0
    · have b1 : b=1 := by linarith
      simpa [h,b1] using hy
    · have hpos : 0<a := lt_of_le_of_ne ha (Ne.symm h)
      have aa:=mul_lt_mul_of_pos_left hx hpos
      have bb:=mul_le_mul_of_nonneg_left (le_of_lt hy) hb
      linarith
  linarith [convexSq x.1 y.1,convexSq x.2.1 y.2.1,convexSq x.2.2 y.2.2]

/-- The terminal step of the development argument, conditional on the actual
star gluing giving a covering. This result does not assume a global tiling. -/
noncomputable def developmentHomeomorph {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    (p : E → ball) (h : IsCoveringMap p) (e : E) : E ≃ₜ ball := by
  haveI : ContractibleSpace ball := ballConvex.contractibleSpace ⟨(0,0,0),by norm_num [ball]⟩
  haveI : LocPathConnectedSpace ball := ballOpen.locPathConnectedSpace
  exact singleSheet p h e

#print axioms developmentHomeomorph
end Census.Geometry
