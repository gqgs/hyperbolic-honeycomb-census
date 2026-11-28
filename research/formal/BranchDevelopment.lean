import Covering
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

namespace Census.Development
open Set Metric Topology
variable {E X : Type*} [TopologicalSpace E] [MetricSpace X] {p : E → X}

/-- A continuous inverse branch through one point over a specified target ball. -/
def HasBranch (p : E → X) (e : E) (r : ℝ) :=
  ∃ s : C(ball (p e) r,E), (∀ x, p (s x) = x.val) ∧
    ∀ h : p e ∈ ball (p e) r, s ⟨p e,h⟩ = e

private theorem openBranch (hp : IsLocalHomeomorph p) {U : Set X} (hu : IsOpen U)
    (s : C(U,E)) (right : ∀ x, p (s x) = x.val) : IsOpenEmbedding s := by
  apply hp.isOpenEmbedding_of_comp _ s.continuous
  rw [show p ∘ s = Subtype.val from funext right]
  exact hu.isOpenEmbedding_subtypeVal

/-- A connected open neighborhood is evenly covered if a local section over
the whole neighborhood passes through every point in its inverse image. -/
theorem evenly_of_sections [T2Space E] (hp : IsLocalHomeomorph p)
    (y : X) (U : Set X) (hy : y ∈ U) (hu : IsOpen U) (connected : IsPreconnected U)
    (localized : ∀ (e : E) (he : p e ∈ U),
      ∃ s : C(U,E), (∀ x, p (s x) = x.val) ∧ s ⟨p e,he⟩ = e) :
    IsEvenlyCovered p y (p ⁻¹' ({y} : Set X)) := by
  classical
  let D := p ⁻¹' U
  let F := p ⁻¹' ({y} : Set X)
  let oy : U := ⟨y,hy⟩
  haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp connected
  have pf (z : F) : p z.val = y := z.property
  haveI : DiscreteTopology F := by
    apply (discreteTopology_iff_locallyInjective y).mpr
    rw [← show p ∘ (Subtype.val : F → E) = fun _ => y from funext pf]
    exact hp.isLocallyInjective.comp_right continuous_subtype_val Subtype.val_injective
  have atY (z : F) : p z.val ∈ U := pf z ▸ oy.property
  choose s right base using fun z : F => localized z.val (atY z)
  have center (z : F) : s z oy = z.val := by
    convert base z using 2
    exact Subtype.ext (pf z).symm
  have unique (a b : C(U,E)) (ha : ∀ x, p (a x) = x.val) (hb : ∀ x, p (b x) = x.val)
      (x : U) (hx : a x = b x) : (a : U → E) = b :=
    (T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective a.continuous b.continuous
      (funext fun t => (ha t).trans (hb t).symm) x hx
  let lift (q : U × F) : D := ⟨s q.2 q.1,by change p (s q.2 q.1) ∈ U; rw [right]; exact q.1.property⟩
  have bij : Function.Bijective lift := by
    constructor
    · rintro ⟨u,z⟩ ⟨u',z'⟩ eq
      have same : s z u = s z' u' := congrArg Subtype.val eq
      have uu : u = u' := Subtype.ext ((right z u).symm.trans ((congrArg p same).trans (right z' u')))
      subst u'
      have ss := unique _ _ (right z) (right z') u same
      exact Prod.ext rfl (Subtype.ext ((center z).symm.trans ((congrFun ss oy).trans (center z'))))
    · intro e
      obtain ⟨t,ht,base'⟩ := localized e.val e.property
      let z : F := ⟨t oy,ht oy⟩
      have ss := unique _ _ ht (right z) oy (center z).symm
      exact ⟨(⟨p e.val,e.property⟩,z),Subtype.ext ((congrFun ss _).symm.trans base')⟩
  have co : Continuous lift := continuous_prod_of_discrete_right.mpr fun z =>
    (s z).continuous.subtype_mk _
  have op : IsOpenMap lift := by
    apply isOpenMap_prod_of_discrete_right.mpr
    intro z
    have embed := openBranch hp hu (s z) (right z)
    intro V hv
    change IsOpen ((fun x : U => lift (x,z)) '' V)
    have eq : (fun x : U => lift (x,z)) '' V = Subtype.val ⁻¹' ((s z) '' V) := by
      ext d
      constructor
      · rintro ⟨u,hu,rfl⟩; exact ⟨u,hu,rfl⟩
      · rintro ⟨u,hu,he⟩; exact ⟨u,hu,Subtype.ext he⟩
    rw [eq]
    exact (embed.isOpenMap _ hv).preimage continuous_subtype_val
  let H := (Equiv.ofBijective lift bij).toHomeomorphOfContinuousOpen co op
  refine ⟨inferInstance,U,oy.property,hu,hu.preimage hp.continuous,H.symm,?_⟩
  intro e
  obtain ⟨q,rfl⟩ := H.surjective e
  rw [H.symm_apply_apply]
  exact (right q.2 q.1).symm

/-- Uniform inverse branches in the target give evenly covered balls. A
Hausdorff topology upstairs suffices. No source distance is used. -/
theorem covering_of_branches [T2Space E] (hp : IsLocalHomeomorph p)
    {r : ℝ} (positive : 0 < r) (branches : ∀ e, HasBranch p e r)
    (balls : ∀ y : X, IsPreconnected (ball y (r/2))) : IsCoveringMap p := by
  classical
  intro y
  let U := ball y (r/2)
  have localized (e : E) (he : p e ∈ U) :
      ∃ s : C(U,E), (∀ x, p (s x) = x.val) ∧ s ⟨p e,he⟩ = e := by
    obtain ⟨s,hs,hc⟩ := branches e
    have inc (x : U) : x.val ∈ ball (p e) r := by
      have h1 : dist x.val y < r/2 := x.property
      have h2 : dist (p e) y < r/2 := he
      change dist x.val (p e) < r
      linarith [dist_triangle_right x.val (p e) y]
    exact ⟨⟨fun x => s ⟨x.val,inc x⟩, s.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
      fun x => hs _,hc _⟩
  exact evenly_of_sections hp y U (mem_ball_self (by linarith)) isOpen_ball (balls y) localized

#print axioms evenly_of_sections
#print axioms covering_of_branches
end Census.Development
