import BranchDevelopment
import Mathlib.Topology.MetricSpace.Isometry

namespace Census.Development
open Set Metric Topology
variable {E X : Type*} [TopologicalSpace E] [MetricSpace X] {p : E → X}

/-- A local homeomorphism supplies inverse branches on small target balls. -/
theorem hasSmallBranch (hp : IsLocalHomeomorph p) (e : E) : ∃ r > 0, HasBranch p e r := by
  obtain ⟨a,he,rfl⟩ := hp e
  obtain ⟨r,hr,inside⟩ := Metric.isOpen_iff.mp a.open_target (a e) (a.map_source he)
  exact ⟨r,hr,⟨fun x => a.symm x.val,continuousOn_iff_continuous_restrict.mp
    (a.continuousOn_invFun.mono inside)⟩,fun x => a.right_inv (inside x.property),fun _ => a.left_inv he⟩

theorem moveBranch {r : ℝ} {e : E} (branch : HasBranch p e r)
    (g : E ≃ₜ E) (k : X ≃ᵢ X) (comm : ∀ x, p (g x) = k (p x)) : HasBranch p (g e) r := by
  obtain ⟨s,right,base⟩ := branch
  have inside (x : ball (p (g e)) r) : k.symm x.val ∈ ball (p e) r := by
    change dist (k.symm x.val) (p e) < r
    rw [← k.dist_eq, k.apply_symm_apply, ← comm]
    exact x.property
  let back : C(ball (p (g e)) r,ball (p e) r) :=
    ⟨fun x => ⟨k.symm x.val,inside x⟩,(k.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨⟨fun x => g (s (back x)),g.continuous.comp (s.continuous.comp back.continuous)⟩,?_,?_⟩
  · intro x; change p (g (s (back x))) = x.val; rw [comm,right]; exact k.apply_symm_apply _
  · intro h
    change g (s (back _)) = g e
    apply congrArg g
    have eq : (back ⟨p (g e),h⟩).val = p e := by change k.symm (p (g e)) = p e; rw [comm,k.symm_apply_apply]
    have mem : p e ∈ ball (p e) r := mem_ball_self (by simpa [mem_ball] using h)
    exact (congrArg s (Subtype.ext eq)).trans (base mem)

/-- All centers in a compact set admit inverse branches of one positive target radius. -/
theorem branchesOnCompact (hp : IsLocalHomeomorph p) (K : Set E) (compact : IsCompact K)
    : ∃ R > 0, ∀ e ∈ K, HasBranch p e R := by
  classical
  choose r pos branches using fun i : K => hasSmallBranch hp i.val
  choose s right base using branches
  let little (i : K) := ball (p i.val) (r i/2)
  have half (i : K) : little i ⊆ ball (p i.val) (r i) :=
    fun x h => lt_trans (show dist x (p i.val) < r i/2 from h) (show r i/2 < r i by have := pos i; linarith)
  let part (i : K) : C(little i,E) := ⟨fun x => s i ⟨x.val,half i x.property⟩,
    (s i).continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have open_part (i : K) : IsOpen (range (part i)) := by
    have comp : p ∘ (part i) = Subtype.val := funext (fun _ => right i _)
    exact (hp.isOpenEmbedding_of_comp (comp ▸ isOpen_ball.isOpenEmbedding_subtypeVal)
      (part i).continuous).isOpen_range
  obtain ⟨t,cover⟩ := compact.elim_finite_subcover (fun i : K => range (part i)) open_part (by
    intro x hx
    let i : K := ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨i,⟨p x,mem_ball_self (by have := pos i; linarith)⟩,base i _⟩)
  have lower (t : Finset K) : ∃ R : ℝ, 0 < R ∧ ∀ i ∈ t, R ≤ r i/2 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨R,hr,hl⟩ := ih
      refine ⟨min R (r i/2),lt_min hr (by have := pos i; linarith),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with eq | hj
      · subst j; exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hl _ hj)
  obtain ⟨R,hr,low⟩ := lower t
  refine ⟨R,hr,?_⟩
  intro e he
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover he)
  obtain ⟨hi,u,hu⟩ := mem_iUnion.mp hi
  have pu : p e = u.val := hu ▸ right i ⟨u.val,half i u.property⟩
  have incl (y : ball (p e) R) : y.val ∈ ball (p i.val) (r i) := by
    have d1 : dist y.val (p e) < R := y.property
    have d2 : dist (p e) (p i.val) < r i/2 := pu ▸ u.property
    change dist y.val (p i.val) < r i
    linarith [dist_triangle y.val (p e) (p i.val),low i hi]
  refine ⟨⟨fun x => s i ⟨x.val,incl x⟩,(s i).continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
    fun _ => right i _,?_⟩
  intro he'
  exact (congrArg (s i) (Subtype.ext pu : (⟨p e,incl ⟨_,he'⟩⟩ : ball (p i.val) (r i)) =
    ⟨u.val,half i u.property⟩)).trans hu

theorem uniformBranches (hp : IsLocalHomeomorph p) (K : Set E) (compact : IsCompact K)
    (move : ∀ a : E, ∃ e ∈ K, ∃ (g : E ≃ₜ E) (k : X ≃ᵢ X),
      g e = a ∧ ∀ x, p (g x) = k (p x)) :
    ∃ R > 0, ∀ e, HasBranch p e R := by
  obtain ⟨R,pos,charts⟩ := branchesOnCompact hp K compact
  refine ⟨R,pos,?_⟩
  intro a
  obtain ⟨e,he,g,k,rfl,comm⟩ := move a
  exact moveBranch (charts e he) g k comm

/-- An equivariant local development of a connected Hausdorff space with compact
representatives is globally one sheet under the stated target hypotheses. -/
noncomputable def compactHomeomorph [T2Space E] [PreconnectedSpace E]
    [SimplyConnectedSpace X] [LocPathConnectedSpace X] (p : E → X) (o : E)
    (hp : IsLocalHomeomorph p) (K : Set E) (compact : IsCompact K)
    (move : ∀ a : E, ∃ e ∈ K, ∃ (g : E ≃ₜ E) (k : X ≃ᵢ X),
      g e = a ∧ ∀ x, p (g x) = k (p x))
    (balls : ∀ (y : X) (r : ℝ), 0 < r → IsPreconnected (ball y r)) : E ≃ₜ X := by
  apply Geometry.singleSheet p _ o
  obtain ⟨R,pos,branches⟩ := uniformBranches hp K compact move
  exact covering_of_branches hp pos branches (fun y => balls y _ (by linarith))

#print axioms uniformBranches
#print axioms compactHomeomorph
end Census.Development
