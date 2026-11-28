import UniformBalls
import Mathlib.Topology.Covering
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

namespace Census
open Set Metric
variable {E X : Type*} [MetricSpace E] [MetricSpace X] {p : E → X} {R : ℝ}

theorem UniformBalls.continuous (h : UniformBalls p R) : Continuous p := by
  apply Metric.continuous_iff.mpr
  intro b ε hε
  refine ⟨min R ε, lt_min h.positive hε, fun a ha => ?_⟩
  rw [h.isometric b a b (lt_of_lt_of_le ha (min_le_left _ _)) (by simpa using h.positive)]
  exact lt_of_lt_of_le ha (min_le_right _ _)

/-- A uniform radius of isometric, surjective ball charts supplies actual
evenly covered neighborhoods, including the case of an empty fiber. -/
theorem UniformBalls.isCoveringMap (h : UniformBalls p R) : IsCoveringMap p := by
  classical
  intro y
  let U := ball y (R/2)
  let F := p ⁻¹' ({y} : Set X)
  let D := p ⁻¹' U
  have hr := h.positive
  have discrete : DiscreteTopology F := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro b
    apply Metric.isOpen_singleton_iff.mpr
    refine ⟨R,hr,fun a ha => ?_⟩
    by_contra neq
    have same : p a.val = p b.val := a.property.trans b.property.symm
    exact (not_le.mpr ha) (h.fibersSeparated same (fun e => neq (Subtype.ext e)))
  have hc (e : D) := h.uniqueCenter (y := y) (e := e.val) e.property
  let center (e : D) : F := ⟨(hc e).exists.choose,(hc e).exists.choose_spec.1⟩
  have cd (e : D) : dist (center e).val e.val < R/2 := (hc e).exists.choose_spec.2
  have imageEq (z : F) : p z.val = y := z.property
  have point (u : U) (z : F) : ∃! a, p a = u.val ∧ dist a z.val < R/2 := by
    apply h.uniqueCenter
    rw [imageEq,dist_comm]
    exact u.property
  let f (e : D) : U × F := (⟨p e.val,e.property⟩,center e)
  let lift (v : U × F) := (point v.1 v.2).exists.choose
  have ld (v : U × F) : dist (lift v) v.2.val < R/2 := (point v.1 v.2).exists.choose_spec.2
  have lp (v : U × F) : p (lift v) = v.1.val := (point v.1 v.2).exists.choose_spec.1
  let g (v : U × F) : D := ⟨lift v, by change p (lift v) ∈ U; rw [lp]; exact v.1.property⟩
  have fg (v : U × F) : f (g v) = v := by
    apply Prod.ext (Subtype.ext (lp v))
    apply Subtype.ext
    apply (hc (g v)).unique (hc (g v)).exists.choose_spec
    exact ⟨imageEq _,by simpa [g,dist_comm] using ld v⟩
  have gf (e : D) : g (f e) = e := by
    apply Subtype.ext
    apply (point (f e).1 (f e).2).unique (point _ _).exists.choose_spec
    exact ⟨rfl,by simpa [f,dist_comm] using cd e⟩
  have cf : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro b ε hε
    have cb := cd b
    refine ⟨min ε (R/2-dist (center b).val b.val),lt_min hε (by linarith),fun a ha => ?_⟩
    have dab : dist a.val b.val < R/2-dist (center b).val b.val := lt_of_lt_of_le ha (min_le_right _ _)
    have ca : dist (center b).val a.val < R/2 := by
      have tri := dist_triangle (center b).val b.val a.val
      rw [dist_comm b.val a.val] at tri
      linarith
    have same : center a = center b := Subtype.ext ((hc a).unique
      (hc a).exists.choose_spec ⟨imageEq _,ca⟩)
    change dist ((⟨p a.val,a.property⟩ : U),center a) ((⟨p b.val,b.property⟩ : U),center b) < ε
    rw [same,dist_prod_same_right]
    change dist (p a.val) (p b.val) < ε
    rw [h.isometric (center b).val a.val b.val (by rw [dist_comm]; linarith)
      (by rw [dist_comm]; linarith)]
    exact lt_of_lt_of_le ha (min_le_left _ _)
  have cg : Continuous g := by
    apply Metric.continuous_iff.mpr
    intro b ε hε
    refine ⟨min R ε,lt_min hr hε,fun a ha => ?_⟩
    rw [Prod.dist_eq,max_lt_iff] at ha
    have dd : dist a.2.val b.2.val < R := lt_of_lt_of_le ha.2 (min_le_left _ _)
    have eq : a.2 = b.2 := by
      apply Subtype.ext
      by_contra ne
      exact (not_le.mpr dd) (h.fibersSeparated ((imageEq _).trans (imageEq _).symm) ne)
    change dist (lift a) (lift b) < ε
    have ad := ld a
    rw [eq] at ad
    have bd := ld b
    rw [← h.isometric b.2.val (lift a) (lift b) (by linarith) (by linarith),lp,lp]
    exact lt_of_lt_of_le ha.1 (min_le_right _ _)
  exact ⟨discrete,U,mem_ball_self (by linarith),isOpen_ball,isOpen_ball.preimage h.continuous,
    ⟨⟨f,g,gf,fg⟩,cf,cg⟩,fun _ => rfl⟩

#print axioms UniformBalls.isCoveringMap
end Census
