import UniformCovering
import Covering

namespace Census
open Set Metric
variable {E X : Type*} [MetricSpace E] [MetricSpace X] {p : E → X}

/-- One isometric ball chart with a prescribed center and radius. -/
structure BallChart (p : E → X) (o : E) (r : ℝ) : Prop where
  isometric : ∀ a b, dist a o < r → dist b o < r → dist (p a) (p b) = dist a b
  fills : ∀ y, dist y (p o) < r → ∃ z, p z = y ∧ dist z o < r

theorem BallChart.recenter {o e : E} {r t : ℝ} (hr : 0 < r) (chart : BallChart p o r)
    (near : dist e o < r/2) (small : t ≤ r/2) : BallChart p e t := by
  have inside {a : E} (h : dist a e < t) : dist a o < r := by linarith [dist_triangle a e o]
  refine ⟨fun a b ha hb => chart.isometric a b (inside ha) (inside hb),?_⟩
  intro y hy
  have d := chart.isometric e o (by linarith) (by simpa using hr)
  obtain ⟨z,hz,hd⟩ := chart.fills y (by linarith [dist_triangle y (p e) (p o)])
  exact ⟨z,hz,by rw [← chart.isometric z e hd (by linarith),hz]; exact hy⟩

theorem BallChart.transport {e : E} {r : ℝ} (h : BallChart p e r)
    (g : E ≃ᵢ E) (k : X ≃ᵢ X) (comm : ∀ x, p (g x) = k (p x)) : BallChart p (g e) r := by
  constructor
  · intro a b ha hb
    obtain ⟨a,rfl⟩ := g.surjective a
    obtain ⟨b,rfl⟩ := g.surjective b
    simpa only [comm,k.dist_eq,g.dist_eq] using
      h.isometric a b (by simpa only [g.dist_eq] using ha) (by simpa only [g.dist_eq] using hb)
  · intro y hy
    obtain ⟨y,rfl⟩ := k.surjective y
    obtain ⟨z,hz,hd⟩ := h.fills y (by simpa only [comm,k.dist_eq] using hy)
    exact ⟨g z,by rw [comm,hz],by simpa only [g.dist_eq] using hd⟩

/-- It suffices to develop every local star over a compact collection of
representatives and move these charts equivariantly onto the whole source. -/
theorem uniformOfCompactRepresentatives (K : Set E) (compact : IsCompact K)
    (charts : ∀ e : K, ∃ r > 0, BallChart p e.val r)
    (move : ∀ a : E, ∃ e ∈ K, ∃ (g : E ≃ᵢ E) (k : X ≃ᵢ X),
      g e = a ∧ ∀ x, p (g x) = k (p x)) : ∃ R, UniformBalls p R := by
  classical
  choose rad positive chart using charts
  obtain ⟨t,cover⟩ := compact.elim_finite_subcover (fun e : K => ball e.val (rad e/2))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by
      have := positive (⟨x,hx⟩ : K); linarith)⟩)
  have lower (s : Finset K) : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ s, R ≤ rad z/2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert z s _ ih =>
      obtain ⟨r,hr,hl⟩ := ih
      refine ⟨min r (rad z/2),lt_min hr (by have := positive z; linarith),?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with eq | hs
      · subst x; exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hl _ hs)
  obtain ⟨R,hr,hl⟩ := lower t
  have allCharts (a : E) : BallChart p a R := by
    obtain ⟨e,he,g,k,rfl,comm⟩ := move a
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cover he)
    obtain ⟨hz,close⟩ := mem_iUnion.mp hz
    exact ((chart z).recenter (positive z) close (hl z hz)).transport g k comm
  exact ⟨R,hr,fun e => (allCharts e).isometric,fun e => (allCharts e).fills⟩

/-- For a connected developed space with these charts, the map itself is the
underlying function of a homeomorphism onto any simply connected, locally
path-connected metric target. The target may be the Klein ball. -/
noncomputable def developCompact [PreconnectedSpace E]
    {Y : Type*} [MetricSpace Y] [SimplyConnectedSpace Y] [LocPathConnectedSpace Y]
    (p : E → Y) (o : E) (K : Set E) (compact : IsCompact K)
    (charts : ∀ e : K, ∃ r > 0, BallChart p e.val r)
    (move : ∀ a : E, ∃ e ∈ K, ∃ (g : E ≃ᵢ E) (k : Y ≃ᵢ Y),
      g e = a ∧ ∀ x, p (g x) = k (p x)) :
    E ≃ₜ Y :=
  let h := uniformOfCompactRepresentatives K compact charts move
  Geometry.singleSheet p h.choose_spec.isCoveringMap o

#print axioms uniformOfCompactRepresentatives
#print axioms developCompact
end Census
