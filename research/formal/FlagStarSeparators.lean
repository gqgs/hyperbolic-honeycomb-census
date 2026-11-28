import FlagStarArithmetic
/-! A single homogeneous separating row can certify a whole pair of cones,
without solving a separate system of dual multipliers at each facet. -/
namespace Census.FlagStarArithmetic
open Set Geometry Projective KleinFlagSimplex

def atCorner (F : Data) (l : Z4) (i : Fin 4) : Int := ∑ k, l k * F.corners i k

theorem expandRow (F : Data) (h : F.Valid) (l : Z4) (x : Point) :
    eval l x = ∑ i, F.coeff x i * (atCorner F l i : ℝ) := by
  unfold eval linear
  simp_rw [← F.expand h x]
  simp only [atCorner,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

structure Separator (L R : Data) (a : Fin 4) where
  row : Z4
  left : ∀ i, 0 ≤ atCorner L row i
  right : ∀ i, atCorner R row i ≤ 0
  apex : atCorner R row a = 0

namespace Separator
variable {L R : Data} {a : Fin 4} (S : Separator L R a)

private theorem term_nonneg (lv : L.Valid) {x : Point} (hl : x ∈ L.body) (i : Fin 4) :
    0 ≤ L.coeff x i * (atCorner L S.row i : ℝ) :=
  mul_nonneg (div_nonneg (hl i) (by exact_mod_cast lv.positive.le)) (by exact_mod_cast S.left i)

theorem vanishes (lv : L.Valid) (rv : R.Valid) {x : Point} (hl : x ∈ L.body) (hr : x ∈ tangent R a) :
    eval S.row x = 0 := by
  apply le_antisymm
  · rw [expandRow R rv]
    apply Finset.sum_nonpos
    intro i _
    by_cases h : i=a
    · simp [h,S.apex]
    · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hr ⟨i,h⟩) (by exact_mod_cast rv.positive.le))
        (by exact_mod_cast S.right i)
  · rw [expandRow L lv]
    exact Finset.sum_nonneg (fun i _ => S.term_nonneg lv hl i)

theorem annihilates (lv : L.Valid) (rv : R.Valid) {x : Point} (hl : x ∈ L.body)
    (hr : x ∈ tangent R a) {r : Fin 4} (strict : 0<atCorner L S.row r) : L.coeff x r = 0 := by
  have total := S.vanishes lv rv hl hr
  rw [expandRow L lv] at total
  have bound := Finset.single_le_sum (f:=fun i => L.coeff x i*(atCorner L S.row i:ℝ))
    (fun i _ => S.term_nonneg lv hl i) (Finset.mem_univ r)
  rw [total] at bound
  apply le_antisymm (nonpos_of_mul_nonpos_left bound (by exact_mod_cast strict))
  exact div_nonneg (hl r) (by exact_mod_cast lv.positive.le)

/-- Walks may cross any facet whose opposite corner is strictly separated. -/
theorem forces (lv : L.Valid) (rv : R.Valid) {x : Point} (hl : x ∈ L.body) (hr : x ∈ R.body)
    {r : Fin 4} (strict : 0<atCorner L S.row r) : x ∈ L.panel r := by
  have zero := S.annihilates lv rv hl (fun r => hr r.val) strict
  exact ⟨hl,(div_eq_zero_iff.mp zero).resolve_right (by exact_mod_cast lv.positive.ne')⟩

theorem clip (lv : L.Valid) (rv : R.Valid)
    (touch : ∀ i, atCorner L S.row i = 0 → 0 ≤ atCorner L (R.adj a) i)
    (tip : 0 < atCorner L (R.adj a) a) {x : Point}
    (hl : x ∈ L.body) (pos : 0 < L.side a x) (hr : x ∈ tangent R a) : 0 < R.side a x := by
  change 0 < eval (R.adj a) x
  rw [expandRow L lv]
  have nn (i : Fin 4) : 0 ≤ L.coeff x i * (atCorner L (R.adj a) i : ℝ) := by
    rcases eq_or_lt_of_le (S.left i) with eq | gt
    · exact mul_nonneg (div_nonneg (hl i) (by exact_mod_cast lv.positive.le))
        (by exact_mod_cast touch i eq.symm)
    · rw [S.annihilates lv rv hl hr gt]; simp
  have active : 0 < L.coeff x a * (atCorner L (R.adj a) a : ℝ) :=
    mul_pos (div_pos pos (by exact_mod_cast lv.positive)) (by exact_mod_cast tip)
  exact lt_of_lt_of_le active (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ a))
end Separator

inductive ClipTest (L R : Data) (a : Fin 4) : Type
  | dual (c : Clip L R a)
  | separated (c : Separator L R a) (lv : L.Valid) (rv : R.Valid)
      (touch : ∀ i, atCorner L c.row i = 0 → 0 ≤ atCorner L (R.adj a) i)
      (tip : 0 < atCorner L (R.adj a) a)

theorem ClipTest.propagate {L R : Data} {a : Fin 4} (c : ClipTest L R a) {x : Point}
    (hl : x ∈ L.body) (pos : 0 < L.side a x) (hr : x ∈ tangent R a) : 0 < R.side a x := by
  cases c with
  | dual d => exact d.propagate hl pos hr
  | separated s lv rv touch tip => exact s.clip lv rv touch tip hl pos hr

inductive PanelTest (L R : Data) (a r : Fin 4) : Type
  | dual (c : Combination (pairRows L R) (opposite (L.adj r)))
  | separated (c : Separator L R a) (lv : L.Valid) (rv : R.Valid) (strict : 0<atCorner L c.row r)

theorem PanelTest.forces {L R : Data} {a r : Fin 4} (c : PanelTest L R a r) {x : Point}
    (hl : x ∈ L.body) (hr : x ∈ R.body) : x ∈ L.panel r := by
  cases c with
  | dual d => exact forcedFacet d hl hr
  | separated s lv rv strict => exact s.forces lv rv hl hr strict

#print axioms Separator.forces
#print axioms Separator.clip
end Census.FlagStarArithmetic
