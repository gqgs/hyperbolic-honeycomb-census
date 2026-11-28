import VertexConeCover
import KleinFlagSimplex
/-! Finite integral implications between oriented affine rows, and tangent
cones of actual material Klein flag simplices. -/
namespace Census.FlagStarArithmetic
open Geometry Projective Set VertexConeCover KleinFlagSimplex
noncomputable abbrev eval (l : Z4) (p : Point) := linear (fun k => (l k : ℝ)) (hom p.val)

structure Combination {H : Type*} [Fintype H] (rows : H → Z4) (target : Z4) where
  scale : Nat
  positive : 0 < scale
  weight : H → Nat
  identity : ∀ k, (scale:Int)*target k = ∑ h, (weight h:Int)*rows h k

namespace Combination
variable {H : Type*} [Fintype H] {rows : H → Z4} {l : Z4} (C : Combination rows l)

include C

theorem value (p : Point) : (C.scale:ℝ)*eval l p = ∑ h, (C.weight h:ℝ)*eval (rows h) p := by
  unfold eval linear
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=H))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc,← Finset.sum_mul]
  congr 1
  exact_mod_cast C.identity i

theorem nonneg (p : Point) (nn : ∀ h, 0≤eval (rows h) p) : 0≤eval l p := by
  have e := C.value p
  have bound : 0 ≤ ∑ h, (C.weight h:ℝ)*eval (rows h) p :=
    Finset.sum_nonneg (fun h _ => mul_nonneg (Nat.cast_nonneg _) (nn h))
  rw [← e] at bound
  exact nonneg_of_mul_nonneg_right bound (by exact_mod_cast C.positive)

theorem strict (p : Point) (nn : ∀ h, 0≤eval (rows h) p) (i : H)
    (wi : 0<C.weight i) (active : 0<eval (rows i) p) : 0<eval l p := by
  classical
  have pos : 0 < (C.weight i:ℝ)*eval (rows i) p := mul_pos (by exact_mod_cast wi) active
  have bd := Finset.single_le_sum (f:=fun h => (C.weight h:ℝ)*eval (rows h) p)
    (fun h _ => mul_nonneg (Nat.cast_nonneg _) (nn h)) (Finset.mem_univ i)
  rw [← C.value] at bd
  exact pos_of_mul_pos_right (lt_of_lt_of_le pos bd) (Nat.cast_nonneg _)
end Combination

def opposite (l : Z4) : Z4 := fun i => -l i
theorem eval_opposite (l : Z4) (p : Point) : eval (opposite l) p = -eval l p := by
  simp [eval,opposite,linear,Finset.sum_neg_distrib]

abbrev Other (a : Fin 4) := {r : Fin 4 // r ≠ a}
def tangent (F : Data) (a : Fin 4) : Set Point := {p | ∀ r : Other a, 0 ≤ F.side r.val p}
def normal (F : Data) (a : Fin 4) (r : Other a) : Ray := fun h => F.adj r.val h.castSucc
def delta (p o : Point) : Vec := ![p.val.x-o.val.x,p.val.y-o.val.y,p.val.z-o.val.z]
theorem relative (F : Data) (a : Fin 4) (r : Other a) (p o : Point) :
    F.side r.val p = F.side r.val o + dotR (normal F a r) (delta p o) := by
  simp [KleinFlagSimplex.Data.side,normal,dotR,delta,mv,hom,four,Fin.sum_univ_three,Fin.sum_univ_four]
  ring

theorem closedTangent (F : Data) (a : Fin 4) : IsClosed (tangent F a) := by
  change IsClosed {p | ∀ r : Other a, 0 ≤ F.side r.val p}
  rw [Set.setOf_forall]
  exact isClosed_iInter (fun r => isClosed_le continuous_const (F.continuous_side r.val))

theorem tangentCover {J : Type*} (F : J → Data) (a : Fin 4) (o : Point)
    (apex : ∀ j (r : Other a), (F j).side r.val o = 0)
    (cert : Octants (fun j => normal (F j) a)) (p : Point) : ∃ j, p ∈ tangent (F j) a := by
  obtain ⟨j,hj⟩ := cert.covers (delta p o)
  exact ⟨j,fun r => by rw [relative (F j) a r p o,apex,zero_add]; exact hj r⟩

theorem bodyOfTangent (F : Data) (a : Fin 4) {x : Point} (h : x ∈ tangent F a)
    (s : 0 ≤ F.side a x) : x ∈ F.body := by
  intro i
  by_cases hi : i=a
  · simpa [hi] using s
  · exact h ⟨i,hi⟩

def clipRows (base other : Data) (a : Fin 4) : (Fin 4 ⊕ Other a) → Z4
  | .inl i => base.adj i
  | .inr r => other.adj r.val

structure Clip (base other : Data) (a : Fin 4) where
  bound : Combination (clipRows base other a) (other.adj a)
  kept : 0 < bound.weight (.inl a)

theorem Clip.propagate {base other : Data} {a : Fin 4} (C : Clip base other a) {x : Point}
    (hb : x ∈ base.body) (active : 0 < base.side a x) (ht : x ∈ tangent other a) :
    0 < other.side a x := by
  apply C.bound.strict x _ (.inl a) C.kept active
  rintro (i|r)
  · exact hb i
  · exact ht r

def pairRows (left right : Data) : (Fin 4 ⊕ Fin 4) → Z4
  | .inl r => left.adj r
  | .inr r => right.adj r

theorem forcedFacet {left right : Data} {r : Fin 4}
    (C : Combination (pairRows left right) (opposite (left.adj r))) {x : Point}
    (hl : x ∈ left.body) (hr : x ∈ right.body) : x ∈ left.panel r := by
  have good : ∀ h, 0 ≤ eval (pairRows left right h) x := by
    rintro (i|i)
    · exact hl i
    · exact hr i
  have nn := C.nonneg x good
  rw [eval_opposite] at nn
  exact ⟨hl,le_antisymm (neg_nonneg.mp nn) (hl r)⟩

#print axioms tangentCover
#print axioms forcedFacet
end Census.FlagStarArithmetic
