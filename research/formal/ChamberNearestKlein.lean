import AmbientCompact
import Mathlib.Topology.Compactness.LocallyFinite

/-! Properness of every closed hyperbolic distance sublevel in the Klein
coordinates of the census. Compact sets of orbit points may subsequently
be bounded using local finiteness of a chamber development. -/
namespace Census.ChamberNearest.Klein
open Geometry Set

private def window (q : ℝ) : Set Triple := {u | 7 * (vec u).dot (vec u) ≤ q}

private theorem windowCompact {q : ℝ} (hq : q < 1) : IsCompact (window q) := by
  apply (isCompact_Icc (α := Triple) (a := (-2,-2,-2)) (b := (2,2,2))).of_isClosed_subset
  · apply isClosed_le _ continuous_const
    dsimp [vec, V.dot]
    fun_prop
  · intro u hu
    change 7*(u.1*u.1+u.2.1*u.2.1+u.2.2*u.2.2) ≤ q at hu
    have x := sq_nonneg u.1
    have y := sq_nonneg u.2.1
    have z := sq_nonneg u.2.2
    have box (t : ℝ) (ht : t^2 ≤ 1) : -2 ≤ t ∧ t ≤ 2 := by
      constructor <;> nlinarith [sq_nonneg (t-1),sq_nonneg (t+1)]
    obtain ⟨xa,xb⟩ := box u.1 (by nlinarith)
    obtain ⟨ya,yb⟩ := box u.2.1 (by nlinarith)
    obtain ⟨za,zb⟩ := box u.2.2 (by nlinarith)
    exact ⟨⟨xa,ya,za⟩,xb,yb,zb⟩

private theorem compactTruncation {q : ℝ} (hq : q < 1) :
    IsCompact {u : Point | 7 * u.val.dot u.val ≤ q} := by
  let embed : window q → Point := fun u => ⟨vec u.val,lt_of_le_of_lt u.property hq⟩
  have eq : {u : Point | 7 * u.val.dot u.val ≤ q} = Set.range embed := by
    ext u
    constructor
    · intro hu
      exact ⟨⟨flat u,hu⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact v.property
  rw [eq]
  letI : CompactSpace (window q) := isCompact_iff_compactSpace.mp (windowCompact hq)
  apply isCompact_range
  apply Metric.continuous_iff.mpr
  intro x ε he
  exact ⟨ε,he,fun _ h => h⟩

/-- Twice the mixed Lorentz numerator exceeds the first squared norm.
The uniform lower bound in the second variable keeps distance sublevels
away from the ideal boundary. -/
theorem mixedLower (o y : Point) :
    1 - 7*o.val.dot o.val ≤ 2*(1 - 7*o.val.dot y.val) := by
  have hy := y.property
  unfold V.dot at *
  nlinarith only [hy,sq_nonneg (o.val.x-y.val.x),sq_nonneg (o.val.y-y.val.y),
    sq_nonneg (o.val.z-y.val.z)]

theorem mixedPositive (o y : Point) : 0 < 1 - 7*o.val.dot y.val := by
  linarith only [mixedLower o y,o.property]

theorem compactCoshSublevel (o : Point) (R : ℝ) :
    IsCompact {y : Point | coshSq o y ≤ R} := by
  let a := 1 - 7*o.val.dot o.val
  have ha : 0 < a := sub_pos.mpr o.property
  by_cases hr : 0 < R
  · let q := 1-a/(4*R)
    have hq : q < 1 := sub_lt_self 1 (div_pos ha (by positivity))
    apply (compactTruncation hq).of_isClosed_subset (isClosed_le (continuousCosh o) continuous_const)
    intro y hy
    let b := 1 - 7*y.val.dot y.val
    let m := 1 - 7*o.val.dot y.val
    have hb : 0 < b := sub_pos.mpr y.property
    have hm : 0 < m := mixedPositive o y
    have small : m^2 ≤ R*(a*b) := (div_le_iff₀ (mul_pos ha hb)).mp hy
    have mix : a ≤ 2*m := mixedLower o y
    have sq : a*a ≤ (2*m)*(2*m) := mul_self_le_mul_self ha.le mix
    have eb : a ≤ (4*R)*b := (mul_le_mul_iff_right₀ ha).mp (by nlinarith only [sq,small])
    have e := (div_le_iff₀ (show 0 < 4*R by positivity)).mpr (by linarith only [eb] : a ≤ b*(4*R))
    change 7*y.val.dot y.val ≤ 1-a/(4*R)
    dsimp [b] at e
    linarith
  · have eq : {y : Point | coshSq o y ≤ R} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have pos : 0 < coshSq o y := div_pos (sq_pos_of_pos (mixedPositive o y))
        (mul_pos ha (sub_pos.mpr y.property))
      exact hr (pos.trans_le hy)
    rw [eq]
    exact isCompact_empty

/-- One marked site in each member of a locally finite family gives a
finite set of distinct marked sites in every hyperbolic distance sublevel. -/
theorem properMarked {J : Type*} (F : J → Set Point) (v : J → Point)
    (hv : ∀ j, v j ∈ F j) (lf : LocallyFinite F) (o : Point) (R : ℝ) :
    {y ∈ Set.range v | coshSq o y ≤ R}.Finite := by
  let U := {y : Point | coshSq o y ≤ R}
  have finiteJ := lf.finite_nonempty_inter_compact (compactCoshSublevel o R)
  apply (finiteJ.image v).subset
  rintro _ ⟨⟨j,rfl⟩,h⟩
  exact ⟨j,⟨v j,hv j,h⟩,rfl⟩

#print axioms compactCoshSublevel
#print axioms properMarked
end Census.ChamberNearest.Klein
