import WaterRegions
import PieceGluing
namespace Census.Waterman
open Set Geometry PieceGluing

structure Frame where
  site : Site ≃ Site
  motion : Motion
  preserves : ∀ x s, motion.toEquiv x ∈ region (site s) ↔ x ∈ region s
  edge : ∀ s t, Adj (site s) (site t) ↔ Adj s t

def Frame.id : Frame :=
  ⟨Equiv.refl _,Motion.id,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
noncomputable def Frame.reflect (u : Dir) : Frame :=
  ⟨⟨step u,step u,step_step u,step_step u⟩,reflection u,equivRegion u,adj_step u⟩
def Frame.then (a b : Frame) : Frame :=
  ⟨a.site.trans b.site,a.motion.then b.motion,fun x s => (b.preserves _ _).trans (a.preserves x s),
    fun s t => (b.edge _ _).trans (a.edge s t)⟩

theorem canReach (s : Site) : ∃ g : Frame, g.site root = s := by
  by_cases eq : s = root
  · exact ⟨Frame.id,eq.symm⟩
  · obtain ⟨u,less⟩ := descending eq
    obtain ⟨g,hg⟩ := canReach (step u s)
    exact ⟨g.then (.reflect u),by change step u (g.site root) = s; rw [hg,step_step]⟩
termination_by s.val.2.toNat
decreasing_by exact (Int.toNat_lt_toNat s.property.2.1).mpr less

theorem wallFixed (u : Dir) (p : Point) (wall : dot (castT u.val) (flat p) = 1) :
    changeFrame u p = p := by
  apply same_lift _ _ (scaleAt u p); rw [changed]
  have fix : flip (castT u.val) (liftPoint p) = liftPoint p := by
    simp [flip,liftPoint,wall]
  rw [fix]

theorem firstWallEq (x : Point) (s : Site) (hr : x ∈ region root) (hs : x ∈ region s) (u : Dir)
    (less : (step u s).val.2 < s.val.2) : dot (castT u.val) (flat x) = 1 := by
  have d : (s.val.2 : ℝ) - dot (castT u.val) (castT s.val.1) < 0 := by
    rw [cast_dot]
    change s.val.2+7*(s.val.2-dot u.val s.val.1) < s.val.2 at less
    exact_mod_cast (show s.val.2-dot u.val s.val.1 < 0 by omega)
  have h := hs (step u s)
  rw [mirrorCost] at h
  have l := nearWindow x hr u
  by_contra ne
  have neg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<7) d)
    (sub_pos.mpr (lt_of_le_of_ne l ne))
  linarith

theorem firstWall (x : Point) (s : Site) (hr : x ∈ region root) (hs : x ∈ region s) (u : Dir)
    (less : (step u s).val.2 < s.val.2) : changeFrame u x = x :=
  wallFixed u x (firstWallEq x s hr hs u less)

theorem rootGallery (x : Point) (s : Site) (hr : x ∈ region root) (hs : x ∈ region s) :
    Gallery region Adj x root s := by
  by_cases eq : s = root
  · subst s; exact .stay _
  · obtain ⟨u,less⟩ := descending eq
    have fix := firstWall x s hr hs u less
    have carries (j : Site) (h : x ∈ region j) : x ∈ region (step u j) :=
      fix ▸ (equivRegion u x j).mpr h
    have rest := rootGallery x (step u s) hr (carries _ hs)
    have path := rest.map (step u) carries (fun i j => (adj_step u i j).mpr)
    rw [step_step] at path
    exact .join (.cross hr (carries _ hr) (adjRoot u)) path
termination_by s.val.2.toNat
decreasing_by exact (Int.toNat_lt_toNat s.property.2.1).mpr less

theorem galleries (x : Point) (i j : Site) (hi : x ∈ region i) (hj : x ∈ region j) :
    Gallery region Adj x i j := by
  obtain ⟨g,atRoot⟩ := canReach i
  obtain ⟨y,rfl⟩ := g.motion.toEquiv.surjective x
  obtain ⟨k,rfl⟩ := g.site.surjective j
  rw [← atRoot] at hi ⊢
  exact (rootGallery y k ((g.preserves _ _).mp hi) ((g.preserves _ _).mp hj)).map g.site
    (fun v => (g.preserves y v).mpr) (fun v w => (g.edge v w).mpr)

abbrev Mosaic := Space region Adj
noncomputable def mosaicChart : Mosaic ≃ₜ Point := chart closedRegion localFinite regionCover galleries
theorem mosaicChart_apply (z : Mosaic) : mosaicChart z = develop region Adj z := rfl

theorem windowCompact : IsCompact {x : T ℝ | Window x} := by
  have closed : IsClosed {x : T ℝ | Window x} := by
    rw [show {x : T ℝ | Window x} = ⋂ u : Dir, {x : T ℝ | dot (castT u.val) x ≤ 1} by ext; simp [Window]]
    apply isClosed_iInter; intro u; apply isClosed_le _ continuous_const; unfold dot; fun_prop
  apply (isCompact_Icc (α := T ℝ) (a:=(-1,-1,-1)) (b:=(1,1,1))).of_isClosed_subset closed
  intro x hx
  have bound := window_bound x hx
  unfold dot at bound
  have a := sq_nonneg x.1
  have b := sq_nonneg x.2.1
  have c := sq_nonneg x.2.2
  have unit (v : ℝ) (h : v^2 < 1) : -1 ≤ v ∧ v ≤ 1 := by
    constructor <;> by_contra! t <;> nlinarith [sq_nonneg (v+1),sq_nonneg (v-1)]
  obtain ⟨la,ua⟩ := unit x.1 (by nlinarith only [a,b,c,bound])
  obtain ⟨lb,ub⟩ := unit x.2.1 (by nlinarith only [a,b,c,bound])
  obtain ⟨lc,uc⟩ := unit x.2.2 (by nlinarith only [a,b,c,bound])
  exact ⟨⟨la,lb,lc⟩,ua,ub,uc⟩

def embedWindow (x : {a : T ℝ // Window a}) : Point :=
  ⟨vec x.val,by have bd := window_bound x.val x.property; change 7*dot x.val x.val < 1; linarith⟩
theorem compactRoot : IsCompact (region root) := by
  have eq : region root = range embedWindow := by
    ext x; constructor
    · intro hx; exact ⟨⟨flat x,(rootWindow _).mp hx⟩,rfl⟩
    · rintro ⟨x,rfl⟩; exact (rootWindow _).mpr x.property
  rw [eq]
  letI : CompactSpace {a : T ℝ // Window a} := isCompact_iff_compactSpace.mp windowCompact
  apply isCompact_range
  exact (Isometry.of_dist_eq (fun _ _ => rfl) : Isometry embedWindow).continuous

def Motion.homeo (g : Geometry.Motion) : Point ≃ₜ Point :=
  ⟨g.toEquiv,g.continuous,g.inv.continuous⟩

/-- Concrete compact representatives and equivariant translates on any developed
copy with this chart, including the side quotient constructed above. -/
theorem translates {Y : Type*} [TopologicalSpace Y] (h : Y ≃ₜ Point) :
    Translates h (h.symm '' region root) := by
  intro a
  obtain ⟨s,hs⟩ := regionCover (h a)
  obtain ⟨g,he⟩ := canReach s
  let e := h.symm (g.motion.toEquiv.symm (h a))
  let move := (h.trans (Motion.homeo g.motion)).trans h.symm
  have eq : g.motion.toEquiv.symm (h a) ∈ region root := by
    apply (g.preserves _ _).mp; rw [g.motion.toEquiv.apply_symm_apply,he]; exact hs
  refine ⟨e,⟨_,eq,rfl⟩,move,g.motion,?_,?_⟩
  · simp [move,e,Motion.homeo]
  · intro x; simp [move,Motion.homeo]

theorem pointConnected : PreconnectedSpace Point := by
  letI : ContractibleSpace Point := coordinateHomeomorph.contractibleSpace_iff.mpr
    (ballConvex.contractibleSpace ⟨(0,0,0),by norm_num [Geometry.ball]⟩)
  infer_instance

/-- A concrete gluing satisfying the covering theorem hypotheses. -/
theorem mosaicHypotheses :
    T2Space Mosaic ∧ PreconnectedSpace Mosaic ∧ Nonempty Mosaic ∧
    IsLocalHomeomorph (develop region Adj) ∧
    ∃ K : Set Mosaic, IsCompact K ∧ Translates (develop region Adj) K := by
  letI := pointConnected
  refine ⟨mosaicChart.symm.t2Space,?_,⟨mosaicChart.symm origin⟩,mosaicChart.isLocalHomeomorph,
    mosaicChart.symm '' region root,compactRoot.image mosaicChart.symm.continuous,translates mosaicChart⟩
  exact mosaicChart.symm.surjective.denseRange.preconnectedSpace mosaicChart.symm.continuous

theorem mosaicCovering : IsCoveringMap (develop region Adj) := by
  obtain ⟨h,_,_,localHome,K,compact,move⟩ := mosaicHypotheses
  letI := h
  exact kleinCovering localHome K compact move
theorem mosaicGlobal : ∃ h : Mosaic ≃ₜ Point, ∀ z, h z = develop region Adj z := by
  obtain ⟨t,c,⟨o⟩,lh,K,hK,mv⟩ := mosaicHypotheses
  letI := t
  letI := c
  exact ⟨globalKlein _ o lh K hK mv,fun _ => rfl⟩
#print axioms mosaicGlobal
#print axioms mosaicChart
#print axioms mosaicHypotheses
#print axioms mosaicCovering
end Census.Waterman
