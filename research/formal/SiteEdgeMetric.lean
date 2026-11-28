import ActualStar
namespace Census.SiteSolids
open Geometry Projective SiteFan

theorem edgeCosh {r : Links.V} (hn : Links.dot r r = 81) {b : Point}
    (eq : flat b = (1/24 : ℝ) • castV r) : coshSq origin b = 64 := by
  have nr : dot (castV r) (castV r) = 81 := by rw [cast_dot,hn]; norm_num
  have q : b.val.dot b.val = (1/24 : ℝ)^2 * dot (castV r) (castV r) := by
    change dot (flat b) (flat b) = _
    rw [eq]; simp [dot]; ring
  rw [nr] at q
  norm_num [coshSq,origin,Geometry.V.dot] at q ⊢
  rw [q]; norm_num

variable {I : Type*} {F : Setup I}

def MetricCorners (v : F.Valid) := ∀ (i : I) (k : Fin 3),
  ∃ b ∈ placedSeeds v i, flat b = (1/24 : ℝ) • F.fan.v i k ∧ coshSq origin b = 64 ∧
    ∀ (t : ℝ) (lo : 0 ≤ t) (hi : t < 1), interp b t lo hi.le ∈ nearSite F.fan

/-- The same matrix placements provide these corners and the local chart.
Every point of the Klein edge segment strictly before its endpoint is in
the chart, with no uniform scaling estimate left implicit. -/
theorem metricRays (v : F.Valid) (h : F.fan.Certificate)
    (norm : ∀ i k, Links.dot (F.fan.ray i k) (F.fan.ray i k) = 81) (i : I) (k : Fin 3) :
    ∃ b ∈ placedSeeds v i, flat b = (1/24 : ℝ) • F.fan.v i k ∧ coshSq origin b = 64 ∧
      ∀ (t : ℝ) (lo : 0 ≤ t) (hi : t < 1), interp b t lo hi.le ∈ nearSite F.fan := by
  obtain ⟨b,hb,eq⟩ := seed_ray v i k
  refine ⟨b,hb,eq,edgeCosh (norm i k) eq,?_⟩
  intro t lo hi
  apply radial_edge h i k _ t lo hi
  change t • flat b = _
  rw [eq,smul_smul]; congr 1; ring

#print axioms metricRays
end Census.SiteSolids
