import KleinFlagSimplex
import KleinDevelopment

/-! The ordinary topological interior in the open Klein ball is the locus
of four strictly positive homogeneous barycentric numerators. -/
namespace Census.KleinFlagSimplex.Data
open Geometry Projective Set Filter Topology
variable (F : KleinFlagSimplex.Data)

theorem interior_iff_strict (h : F.Valid) (x : Point) :
    x ∈ interior F.body ↔ ∀ r, 0 < F.side r x := by
  constructor
  · intro inside r
    have weak : 0 ≤ F.side r x := (interior_subset inside) r
    by_contra bad
    have zero := le_antisymm (le_of_not_gt bad) weak
    let y := F.point h r
    have pos : 0 < F.side r y := by
      rw [show F.side r y = _ from F.side_point h r r,if_pos rfl]
      exact div_pos (by exact_mod_cast h.positive) (by exact_mod_cast h.future r)
    let l (v : Triple) : ℝ := (F.adj r 0:ℝ)*v.1 + (F.adj r 1:ℝ)*v.2.1 +
      (F.adj r 2:ℝ)*v.2.2 + F.adj r 3
    have eval (p : Point) : F.side r p = l (flat p) := by rw [F.side_as_linear,affineLinear]; rfl
    let ray := fun t : ℝ => (1+t) • flat x - t • flat y
    have cont : Continuous ray := by dsimp [ray]; fun_prop
    have origin : ray 0 = flat x := by simp [ray]
    have openFlat : IsOpenMap flat := ballOpen.isOpenMap_subtype_val.comp coordinateHomeomorph.isOpenMap
    have near : ray ⁻¹' (flat '' interior F.body) ∈ 𝓝 (0 : ℝ) :=
      ((openFlat _ isOpen_interior).preimage cont).mem_nhds (by
        change ray 0 ∈ flat '' interior F.body
        rw [origin]
        exact mem_image_of_mem _ inside)
    obtain ⟨d,hd,patch⟩ := Metric.mem_nhds_iff.mp near
    have small : d/2 ∈ Metric.ball (0 : ℝ) d := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
      exact half_lt_self hd
    obtain ⟨z,hz,eq⟩ := patch small
    have val : l (ray (d/2)) = (1+d/2)*l (flat x) - d/2*l (flat y) := by
      dsimp [l,ray,flat,xyz]
      ring
    have atZ : F.side r z = -(d/2 * F.side r y) := by
      rw [eval z,eq,val,←eval x,←eval y,zero,mul_zero,zero_sub]
    have nz := (interior_subset hz : z ∈ F.body) r
    rw [atZ] at nz
    exact (not_lt_of_ge nz) (neg_neg_of_pos (mul_pos (half_pos hd) pos))
  · intro pos
    let U := ⋂ r, {z | 0 < F.side r z}
    have op : IsOpen U := isOpen_iInter_of_finite (fun r => isOpen_lt continuous_const (F.continuous_side r))
    have sub : U ⊆ F.body := fun z hz r => (mem_iInter.mp hz r).le
    exact (interior_maximal sub op) (mem_iInter.mpr pos)

#print axioms interior_iff_strict
end Census.KleinFlagSimplex.Data
