import CompactBranches
import AmbientCompact

namespace Census.Geometry
open Set Metric Topology
open Development
set_option maxHeartbeats 1000000

noncomputable def coordinateHomeomorph : Point ≃ₜ ball :=
  ⟨kleinEquiv,flatContinuous.subtype_mk _,(show Isometry kleinEquiv.symm from
    Isometry.of_dist_eq fun _ _ => rfl).continuous⟩

private theorem pointLocalPath : LocPathConnectedSpace Point := by
  letI : LocPathConnectedSpace ball := ballOpen.locPathConnectedSpace
  exact coordinateHomeomorph.isOpenEmbedding.locPathConnectedSpace

theorem continuousDistancePair : Continuous (fun q : Point × Point => coshSq q.1 q.2) := by
  have cx : Continuous (fun b : Point => b.val.x) := continuous_fst.comp flatContinuous
  have cy : Continuous (fun b : Point => b.val.y) := continuous_fst.comp (continuous_snd.comp flatContinuous)
  have cz : Continuous (fun b : Point => b.val.z) := continuous_snd.comp (continuous_snd.comp flatContinuous)
  have dotC (f g : Point × Point → Point) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun b => (f b).val.dot (g b).val) :=
    (((cx.comp hf).mul (cx.comp hg)).add ((cy.comp hf).mul (cy.comp hg))).add ((cz.comp hf).mul (cz.comp hg))
  have inner (f g : Point × Point → Point) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun b => 1-7*(f b).val.dot (g b).val) := continuous_const.sub (continuous_const.mul (dotC f g hf hg))
  apply Continuous.div
  · exact (inner _ _ continuous_fst continuous_snd).pow _
  · exact (inner _ _ continuous_fst continuous_fst).mul (inner _ _ continuous_snd continuous_snd)
  · intro b
    exact mul_ne_zero (sub_pos.mpr b.1.property).ne' (sub_pos.mpr b.2.property).ne'

/-- Every small intrinsic distance-cosine neighborhood lies inside the
corresponding coordinate ball, uniformly even near the ideal boundary. -/
theorem coordinateNear {R : ℝ} (hr : 0 < R) {x y : Point} (h : coshSq x y < 1+R^2) :
    y ∈ Metric.ball x R := by
  have cb := coordinateBound x y
  have sx := sq_nonneg (x.val.x-y.val.x)
  have sy := sq_nonneg (x.val.y-y.val.y)
  have sz := sq_nonneg (x.val.z-y.val.z)
  have small {a b : ℝ} (h : (a-b)^2 < R^2) : |b-a| < R := by
    rw [abs_lt]; constructor <;> nlinarith only [h,hr]
  change max |y.val.x-x.val.x| (max |y.val.y-x.val.y| |y.val.z-x.val.z|) < R
  exact max_lt (small (by linarith)) (max_lt (small (by linarith)) (small (by linarith)))

variable {E : Type*} [TopologicalSpace E] {p : E → Point}

abbrev Translates (p : E → Point) (K : Set E) :=
  ∀ a : E, ∃ e ∈ K, ∃ (g : E ≃ₜ E) (k : Motion), g e = a ∧ ∀ x, p (g x) = k.toEquiv (p x)

/-- Equivariant charts over compact representatives develop as a covering of
the actual Klein ball. Target translates need only preserve coshSq. -/
theorem kleinCovering [T2Space E] (hp : IsLocalHomeomorph p) (K : Set E) (hk : IsCompact K)
    (move : Translates p K) : IsCoveringMap p := by
  classical
  letI := pointLocalPath
  obtain ⟨R,hr,branches⟩ := branchesOnCompact hp K hk
  intro y
  let V := {q : Point × Point | coshSq q.1 q.2 < 1+R^2}
  have diag : (y,y) ∈ V := by change coshSq y y < 1+R^2; rw [selfCosh]; linarith [sq_pos_of_pos hr]
  have op : IsOpen V := isOpen_lt continuousDistancePair continuous_const
  obtain ⟨W,hW,hy,inside⟩ := exists_nhds_square (op.mem_nhds diag)
  obtain ⟨U,⟨hU,hyU,conn⟩,sub⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp (hW.mem_nhds hy)
  have near (u v : U) : coshSq u.val v.val < 1+R^2 := 
    @inside (u.val,v.val) ⟨sub u.property,sub v.property⟩
  apply evenly_of_sections hp y U hyU hU conn.isPreconnected
  intro a ha
  obtain ⟨e,he,g,k,rfl,comm⟩ := move a
  obtain ⟨s,right,center⟩ := branches e he
  have atX (x : U) : k.toEquiv.symm x.val ∈ Metric.ball (p e) R := by
    apply coordinateNear hr
    calc
      coshSq (p e) (k.toEquiv.symm x.val) = coshSq (k.toEquiv (p e)) (k.toEquiv (k.toEquiv.symm x.val)) := (k.metric _ _).symm
      _ = coshSq (p (g e)) x.val := by rw [comm,k.toEquiv.apply_symm_apply]
      _ < 1+R^2 := near ⟨_,ha⟩ x
  let back : C(U,Metric.ball (p e) R) := ⟨fun x => ⟨k.toEquiv.symm x.val,atX x⟩,
    (k.inv.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨⟨fun x => g (s (back x)),g.continuous.comp (s.continuous.comp back.continuous)⟩,?_,?_⟩
  · intro x
    change p (g (s (back x))) = x.val
    rw [comm,right]; exact k.toEquiv.apply_symm_apply _
  · change g (s (back ⟨_,ha⟩)) = g e
    apply congrArg g
    have eq : (back ⟨p (g e),ha⟩).val = p e := by
      change k.toEquiv.symm (p (g e)) = p e
      rw [comm,k.toEquiv.symm_apply_apply]
    exact (congrArg s (Subtype.ext eq)).trans (center (mem_ball_self hr))

/-- The resulting homeomorphism has the prescribed developing map as its
underlying function. Hausdorffness and compact representative data remain
explicit obligations on a chamber construction. -/
noncomputable def globalKlein [T2Space E] [PreconnectedSpace E] (p : E → Point)
    (o : E) (hp : IsLocalHomeomorph p) (K : Set E) (hk : IsCompact K) (move : Translates p K) :
    E ≃ₜ Point := by
  letI := pointLocalPath
  letI : ContractibleSpace Point := coordinateHomeomorph.contractibleSpace_iff.mpr
    (ballConvex.contractibleSpace ⟨(0,0,0),by norm_num [ball]⟩)
  exact singleSheet p (kleinCovering hp K hk move) o

@[simp] theorem globalKlein_apply [T2Space E] [PreconnectedSpace E] (p : E → Point)
    (o : E) (hp : IsLocalHomeomorph p) (K : Set E) (hk : IsCompact K) (move : Translates p K)
    (e : E) : globalKlein p o hp K hk move e = p e := rfl

#print axioms kleinCovering
#print axioms globalKlein
#print axioms globalKlein_apply
end Census.Geometry
