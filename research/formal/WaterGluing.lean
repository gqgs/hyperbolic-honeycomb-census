import WaterFaces
import Mathlib.Data.Set.Finite.Powerset
namespace Census.Waterman
open Geometry Set Projective SiteSolids PieceGluing

def family : Family := {A | ∃ us f, A = orbitCell us f}
abbrev Index := {A : Cell // A ∈ family}
def domain (i : Index) := i.val
def commonFace (i j : Index) := face i.val (i.val ∩ j.val) ∧ face j.val (i.val ∩ j.val)

theorem familyModels (A : Cell) (h : A ∈ family) : ∃ k g, modelCopy A k g := by
  obtain ⟨us,f,rfl⟩ := h
  exact ⟨setup4.kind f,(motion physical f).then (word us).motion,by
    unfold modelCopy orbitCell cell Motion.then; rw [Set.image_image]; rfl⟩

theorem familyFaces (A B : Cell) (ha : A ∈ family) (hb : B ∈ family) (ne : A ≠ B) :
    A ∩ B = ∅ ∨ face A (A ∩ B) ∧ face B (A ∩ B) := by
  obtain ⟨us,f,rfl⟩ := ha
  obtain ⟨vs,g,rfl⟩ := hb
  rcases Set.eq_empty_or_nonempty (orbitCell us f ∩ orbitCell vs g) with eq|meet
  · exact Or.inl eq
  · refine Or.inr ⟨orbitFace us vs f g ne meet,?_⟩
    rw [inter_comm]; exact orbitFace vs us g f ne.symm (by rwa [inter_comm])

theorem compactDomain (i : Index) : IsCompact (domain i) := by
  obtain ⟨k,g,eq⟩ := familyModels i.val i.property
  change IsCompact i.val
  rw [eq]; exact (compactSolid k).image g.continuous

theorem uniformDiameter : ∃ M : ℝ, 0 ≤ M ∧ ∀ us f, ∀ x ∈ orbitCell us f,
    ∀ y ∈ orbitCell us f, coshSq x y ≤ M := by
  let A : Set Point := ⋃ f : Fin 56, cell (motion physical) setup4.kind f
  have cp : IsCompact A := isCompact_iUnion (fun f => (compactSolid _).image (motion physical f).continuous)
  obtain ⟨m,bound⟩ := ((cp.prod cp).image continuousDistancePair).bddAbove
  refine ⟨max 0 m,le_max_left _ _,?_⟩
  rintro us f _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [(word us).motion.metric]
  exact (bound ⟨(x,y),⟨mem_iUnion.mpr ⟨f,hx⟩,mem_iUnion.mpr ⟨f,hy⟩⟩,rfl⟩).trans (le_max_right _ _)

theorem finiteTouching (U : Set Point) (q : ℝ) (hq : 0 ≤ q) (small : q < 1)
    (uniform : ∀ y ∈ U, speed y ≤ q^2) : {A : Cell | A ∈ family ∧ (A ∩ U).Nonempty}.Finite := by
  obtain ⟨M,nnM,diam⟩ := uniformDiameter
  obtain ⟨N,hN⟩ := exists_int_gt ((M+1)/(1-q))
  let S := {s : Site | s.val.2 ≤ N}
  apply (((finiteHeight N).powerset).image (fun T : Set Site => hull (located '' T))).subset
  rintro A ⟨⟨us,f,rfl⟩,x,hx,hU⟩
  let c := (word us).motion.toEquiv (circumcenter f)
  refine ⟨{s : Site | c ∈ region s},?_,(orbitDelaunay us f).symm⟩
  intro s hs
  have mem : located s ∈ orbitCell us f := by
    rw [orbitDelaunay]; exact fun l bound => bound _ ⟨s,hs,rfl⟩
  have h := diam us f x hx _ mem
  rw [distanceToSite,div_le_iff₀ (lift_pos x)] at h
  have den : pair (liftPoint x) (liftPoint x) ≤ 1 := by
    change 1*1-7*dot (flat x) (flat x) ≤ 1; linarith [nn (flat x)]
  have cs : cost x s ≤ M+1 := by
    nlinarith only [h,mul_le_mul_of_nonneg_left den nnM,sq_nonneg (cost x s-1),nnM]
  have le := (cost_lower x s hq (uniform x hU)).trans cs
  have up : (s.val.2:ℝ) ≤ (M+1)/(1-q) := (le_div_iff₀ (sub_pos.mpr small)).mpr (by linarith only [le])
  exact_mod_cast up.trans hN.le

theorem orbitLocallyFinite : LocallyFinite domain := by
  intro x
  let q := (1+speed x)/2
  have sx : speed x < 1 := x.property
  have px : 0 ≤ speed x := mul_nonneg (by norm_num) (nn _)
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have sm : q < 1 := by dsimp [q]; linarith
  have sq : speed x < q^2 := by dsimp [q]; nlinarith [sq_pos_of_pos (sub_pos.mpr sx)]
  let U := {y : Point | speed y < q^2}
  refine ⟨U,(isOpen_lt speed_cont continuous_const).mem_nhds sq,?_⟩
  have h := (finiteTouching U q hq sm (fun _ hy => le_of_lt hy)).preimage (f := (Subtype.val : Index → Cell))
    Subtype.val_injective.injOn
  exact h.subset (fun i hi => ⟨i.property,hi⟩)

theorem boundedCellCount (R : ℝ) : {A : Cell | A ∈ family ∧ ∃ x ∈ A, coshSq origin x ≤ R}.Finite := by
  let T := max 1 R
  have one : 1 ≤ T := le_max_left _ _
  have pos : 0 < T := lt_of_lt_of_le zero_lt_one one
  let q := 1-1/(2*T)
  have h : 0 < 1/(2*T) := by positivity
  have small : q < 1 := by dsimp [q]; linarith
  have hq : 0 ≤ q := by dsimp [q]; apply sub_nonneg.mpr; apply (div_le_one (by positivity)).mpr; linarith
  let U := {x : Point | coshSq origin x ≤ R}
  have near (x : Point) (hU : x ∈ U) : speed x ≤ q^2 := by
    have sx : speed x < 1 := x.property
    have eq : coshSq origin x = 1/(1-speed x) := by
      simp [coshSq,origin,speed,dot,flat,xyz,V.dot]
    have b : 1/(1-speed x) ≤ T := eq ▸ (le_trans hU (le_max_right _ _))
    have t := (div_le_iff₀ (sub_pos.mpr sx)).mp b
    have k : 1/T ≤ 1-speed x := (div_le_iff₀ pos).mpr (by linarith only [t,mul_comm T (1-speed x)])
    have r : q^2 = 1-1/T+(1/(2*T))^2 := by dsimp [q]; field_simp [pos.ne']; ring
    rw [r]; linarith [sq_nonneg (1/(2*T))]
  exact finiteTouching U q hq small near

theorem coversDomain (x : Point) : ∃ i, x ∈ domain i := by
  obtain ⟨us,f,h⟩ := orbitCovers x
  exact ⟨⟨_,us,f,rfl⟩,h⟩

/-- Glue separate copies of the entire actual model solids along their common
proper exposed faces, including lower-dimensional faces. -/
abbrev PrimalGluing := Space domain commonFace
noncomputable def primalChart : PrimalGluing ≃ₜ Point :=
  chart (fun i => (compactDomain i).isClosed) orbitLocallyFinite coversDomain (by
    intro x i j hi hj
    by_cases h : i = j
    · subst j; exact .stay _
    · apply Gallery.cross hi hj
      have ne : i.val ≠ j.val := fun eq => h (Subtype.ext eq)
      exact (familyFaces _ _ i.property j.property ne).resolve_left
        ((Set.nonempty_iff_ne_empty.mp ⟨x,hi,hj⟩)))
theorem primalHypotheses :
    T2Space PrimalGluing ∧ PreconnectedSpace PrimalGluing ∧ Nonempty PrimalGluing ∧
    IsLocalHomeomorph (develop domain commonFace) ∧
    ∃ K : Set PrimalGluing, IsCompact K ∧ Translates (develop domain commonFace) K := by
  letI := pointConnected
  exact ⟨primalChart.symm.t2Space,primalChart.symm.surjective.denseRange.preconnectedSpace primalChart.symm.continuous,
    ⟨primalChart.symm origin⟩,primalChart.isLocalHomeomorph,primalChart.symm '' region root,
    compactRoot.image primalChart.symm.continuous,translates primalChart⟩
theorem primalGlobal : ∃ h : PrimalGluing ≃ₜ Point, ∀ z, h z = develop domain commonFace z := by
  obtain ⟨t,c,⟨o⟩,lh,K,hK,mv⟩ := primalHypotheses
  letI := t
  letI := c
  exact ⟨globalKlein _ o lh K hK mv,fun _ => rfl⟩
#print axioms boundedCellCount
#print axioms primalHypotheses
#print axioms primalGlobal
end Census.Waterman
