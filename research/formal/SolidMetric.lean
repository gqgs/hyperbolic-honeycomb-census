import Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Census.Geometry

def zDen : Kind → Int | .tetra => 5 | .truncatedTetra => 9 | .truncatedOcta => 6
def ip (a b : Z3) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def gap (k : Kind) (a : Z3) := zDen k ^ 2 - 7 * ip a a
def numerator (k : Kind) (a b : Z3) := (zDen k ^ 2 - 7 * ip a b)^2
def edge (k : Kind) (a b : Z3) := numerator k a b == 64 * gap k a * gap k b

def siteCheck (k : Kind) : Bool := (sites k).all fun a =>
  0 < gap k a && ((sites k).filter (edge k a)).length == 3 &&
    (sites k).all fun b => a == b || 64 * gap k a * gap k b ≤ numerator k a b

theorem integerSiteCheck (k : Kind) : siteCheck k = true := by cases k <;> decide +kernel

theorem positiveGap (k : Kind) {a : Z3} (ha : a ∈ sites k) : 0 < gap k a := by
  have t := List.all_eq_true.mp (integerSiteCheck k) a ha
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1

theorem everySiteHasThreeEdges (k : Kind) {a : Z3} (ha : a ∈ sites k) :
    ((sites k).filter (edge k a)).length = 3 := by
  have t := List.all_eq_true.mp (integerSiteCheck k) a ha
  exact of_decide_eq_true (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).2)

theorem denominatorCast (k : Kind) : (zDen k : ℝ) = denom k := by cases k <;> rfl
theorem denomPositive (k : Kind) : 0 < denom k := by cases k <;> norm_num [denom]

theorem dotCoord (k : Kind) (a b : Z3) :
    (coord k a).dot (coord k b) = (ip a b : ℝ) / (denom k)^2 := by
  push_cast [coord,V.dot,ip]
  field_simp [ne_of_gt (denomPositive k)]

theorem gapCoord (k : Kind) (a : Z3) :
    1 - 7 * (coord k a).dot (coord k a) = (gap k a : ℝ) / (denom k)^2 := by
  rw [dotCoord]
  push_cast [gap,denominatorCast]
  field_simp [ne_of_gt (denomPositive k)]

noncomputable def placedSite (k : Kind) (a : Z3) (h : a ∈ sites k) : Point :=
  ⟨coord k a,by
    have pos : (0:ℝ) < (gap k a : ℝ) := by exact_mod_cast positiveGap k h
    have := (gapCoord k a).symm ▸ div_pos pos (sq_pos_of_pos (denomPositive k))
    exact sub_pos.mp this⟩

theorem siteDistance (k : Kind) {a b : Z3} (ha : a ∈ sites k) (hb : b ∈ sites k) :
    coshSq (placedSite k a ha) (placedSite k b hb) =
      (numerator k a b : ℝ) / ((gap k a : ℝ) * (gap k b : ℝ)) := by
  change (1-7*(coord k a).dot (coord k b))^2 /
    ((1-7*(coord k a).dot (coord k a))*(1-7*(coord k b).dot (coord k b))) = _
  rw [gapCoord,gapCoord,dotCoord]
  have pa : (0:ℝ) < (gap k a : ℝ) := by exact_mod_cast positiveGap k ha
  have pb : (0:ℝ) < (gap k b : ℝ) := by exact_mod_cast positiveGap k hb
  push_cast [numerator,denominatorCast]
  field_simp [ne_of_gt pa,ne_of_gt pb,ne_of_gt (denomPositive k)]

theorem edge_iff_distance (k : Kind) {a b : Z3} (ha : a ∈ sites k) (hb : b ∈ sites k) :
    edge k a b = true ↔ coshSq (placedSite k a ha) (placedSite k b hb) = 64 := by
  rw [siteDistance]
  have pa : (0:ℝ) < (gap k a : ℝ) := by exact_mod_cast positiveGap k ha
  have pb : (0:ℝ) < (gap k b : ℝ) := by exact_mod_cast positiveGap k hb
  rw [div_eq_iff (ne_of_gt (mul_pos pa pb))]
  simp only [edge,beq_iff_eq]
  rw [← mul_assoc]
  exact_mod_cast Iff.rfl

#print axioms integerSiteCheck
#print axioms edge_iff_distance
end Census.Geometry
