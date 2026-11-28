import PanelDevelopment
namespace Census.PanelDevelopment.Panels
open Set Geometry Topology
variable {I : Type*} (P : Panels I)

/-- A genuine symmetry of the entire labeled development. -/
structure Reindex where
  indices : Equiv.Perm I
  motion : Motion
  body : ∀ i x, x ∈ P.body i ↔ motion.toEquiv x ∈ P.body (indices i)
  contact : ∀ i j x, x ∈ P.contact i j ↔ motion.toEquiv x ∈ P.contact (indices i) (indices j)

namespace Reindex
variable {P}
def inv (s : P.Reindex) : P.Reindex where
  indices := s.indices.symm
  motion := s.motion.inv
  body i x := by simpa [Motion.inv] using (s.body (s.indices.symm i) (s.motion.toEquiv.symm x)).symm
  contact i j x := by simpa [Motion.inv] using (s.contact (s.indices.symm i) (s.indices.symm j) (s.motion.toEquiv.symm x)).symm

def onBody (s : P.Reindex) (i : I) (x : P.body i) : P.body (s.indices i) :=
  ⟨s.motion.toEquiv x.val,(s.body _ _).mp x.property⟩
theorem continuousBody (s : P.Reindex) (i : I) : Continuous (s.onBody i) :=
  (s.motion.continuous.comp continuous_subtype_val).subtype_mk _
def move (s : P.Reindex) : P.Space → P.Space :=
  Quotient.lift (fun a : P.Piece => P.inc (s.indices a.1) (s.onBody a.1 a.2)) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    apply P.same.mpr
    exact ⟨congrArg s.motion.toEquiv h.1,(s.contact _ _ _).mp h.2⟩)
theorem continuousMove (s : P.Reindex) : Continuous s.move :=
  (continuous_sigma (fun i => (P.continuousInc (s.indices i)).comp (s.continuousBody i))).quotient_lift _
theorem equivariant (s : P.Reindex) (z : P.Space) : P.develop (s.move z) = s.motion.toEquiv (P.develop z) := by
  induction z using Quotient.inductionOn with | _ a => rfl
private theorem include_eq {i j : I} (e : i=j) {x : P.body i} {y : P.body j} (v : x.val=y.val) : P.inc i x = P.inc j y := by
  subst j; exact P.same.mpr ⟨v,P.refl _ x.property⟩
noncomputable def homeo (s : P.Reindex) : P.Space ≃ₜ P.Space where
  toFun := s.move
  invFun := s.inv.move
  left_inv a := by
    induction a using Quotient.inductionOn with | _ a =>
      obtain ⟨i,x⟩ := a
      exact include_eq (s.indices.symm_apply_apply i) (s.motion.toEquiv.symm_apply_apply x.val)
  right_inv a := by
    induction a using Quotient.inductionOn with | _ a =>
      obtain ⟨i,x⟩ := a
      exact include_eq (s.indices.apply_symm_apply i) (s.motion.toEquiv.apply_symm_apply x.val)
  continuous_toFun := s.continuousMove
  continuous_invFun := s.inv.continuousMove
end Reindex

/-- Finitely many label orbits produce compact representatives in the
actual glued space. No ambient properness or discreteness is presupposed. -/
theorem compactReps (K : Set I) (finite : K.Finite)
    (reps : ∀ j, ∃ i ∈ K, ∃ s : P.Reindex, s.indices i = j) :
    ∃ T : Set P.Space, IsCompact T ∧ Translates P.develop T := by
  let T := ⋃ i : K, range (P.inc i.val)
  letI := finite.fintype
  have compact (i : K) : IsCompact (range (P.inc i.val)) := by
    letI : CompactSpace (P.body i.val) := isCompact_iff_compactSpace.mp (P.compact _)
    exact isCompact_range (P.continuousInc _)
  refine ⟨T,isCompact_iUnion compact,?_⟩
  intro a
  induction a using Quotient.inductionOn with | _ a =>
    obtain ⟨j,y⟩ := a
    obtain ⟨i,hi,s,e⟩ := reps j
    subst j
    let x : P.body i := ⟨s.motion.toEquiv.symm y.val,(s.body _ _).mpr (by simp)⟩
    exact ⟨P.inc i x,mem_iUnion.mpr ⟨⟨i,hi⟩,x,rfl⟩,s.homeo,s.motion,
      P.same.mpr ⟨s.motion.toEquiv.apply_symm_apply _,P.refl _ (s.onBody _ x).property⟩,s.equivariant⟩

/-- Finite prototype orbits, a connected gallery graph and finite local
stars suffice for the development of a variable-shape flag system. -/
noncomputable def global (i : I) (x : P.body i) (pieces : ∀ j, IsPreconnected (P.body j))
    (reach : ∀ j, Relation.ReflTransGen P.Joins i j) (stars : P.LocalStars)
    (K : Set I) (finite : K.Finite) (reps : ∀ j, ∃ k ∈ K, ∃ s : P.Reindex, s.indices k = j) :
    P.Space ≃ₜ Point := by
  letI := P.preconnected i x pieces reach
  let compact := P.compactReps K finite reps
  exact globalKlein P.develop (P.inc i x) (P.localDevelop stars) compact.choose compact.choose_spec.1 compact.choose_spec.2

@[simp] theorem global_apply (i : I) (x : P.body i) (pieces : ∀ j, IsPreconnected (P.body j))
    (reach : ∀ j, Relation.ReflTransGen P.Joins i j) (stars : P.LocalStars)
    (K : Set I) (finite : K.Finite) (reps : ∀ j, ∃ k ∈ K, ∃ s : P.Reindex, s.indices k = j) (a : P.Space) :
    P.global i x pieces reach stars K finite reps a = P.develop a := rfl

/-- A developed neighborhood meets only labels in the single finite point
star. Distinct abstract lifts with coincident images are accounted for. -/
theorem locallyFiniteOf (e : P.Space ≃ₜ Point) (he : ∀ z, e z = P.develop z) : LocallyFinite P.body := by
  intro x
  obtain ⟨a,rfl⟩ := e.surjective x
  induction a using Quotient.inductionOn with | _ a =>
    obtain ⟨i,p⟩ := a
    let V := P.tube (P.labels i p.val)
    refine ⟨e '' V,(e.isOpenMap V (P.openTube _)).mem_nhds ⟨P.inc i p,P.labels_mem i p,rfl⟩,?_⟩
    apply (P.finiteLabels i p.val).subset
    rintro j ⟨y,hy,z,hz,eq⟩
    let t : P.body j := ⟨y,hy⟩
    have same : z = P.inc j t := e.injective (eq.trans (he (P.inc j t)).symm)
    exact P.tubeLabel (i:=j) (x:=t) (same ▸ hz)

#print axioms locallyFiniteOf
#print axioms compactReps
#print axioms global
end Census.PanelDevelopment.Panels
