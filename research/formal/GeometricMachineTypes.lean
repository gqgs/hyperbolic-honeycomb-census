import GeometricMachineNames

namespace Census.Geometry.Recovery.Machine
open Set
abbrev Signature {X : Family} (f : Flag X) (t : Fin 7) := ∀ i j : Fin 3,
  81 * coshSq (f.neighbor i) (f.neighbor j) = (UniversalSite.neighborCode t i j : ℝ)
theorem Names.signature {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w) :
    Signature f (tag k w) := fun i j => (h.metric i j).trans (congrArg Int.cast (tag_exact h.good i j))
private theorem uniq {X : Family} {f : Flag X} {t s : Fin 7} (u : Signature f t) (v : Signature f s) : t=s := by
  have ck : ∀ t s : Fin 7, (∀ i j : Fin 3, UniversalSite.neighborCode t i j=UniversalSite.neighborCode s i j) → t=s := by decide +kernel
  apply ck
  intro i j
  exact_mod_cast (u i j).symm.trans (v i j)
theorem typed {X : Family} (f : Flag X) : ∃! t : Fin 7, Signature f t := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
  exact ⟨_,h.signature,fun _ p => uniq p h.signature⟩

noncomputable def flagType {X : Family} (f : Flag X) : Fin 7 := (typed f).choose
theorem type_metric {X : Family} (f : Flag X) : Signature f (flagType f) := (typed f).choose_spec.1
theorem Names.tag_eq {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w) : flagType f=tag k w :=
  uniq (type_metric f) h.signature

theorem type_invariant {X Y : Family} {f : Flag X} {h : Flag Y} {g : Motion}
    (ns : ∀ i, g.toEquiv (f.neighbor i)=h.neighbor i) : flagType f=flagType h := by
  apply uniq (f:=f) (type_metric f)
  intro i j
  rw [←g.metric,ns,ns]
  exact type_metric h i j

noncomputable def faceStep {X : Family} (f : Flag X) := reorder (Equiv.swap 0 1) (Edge.next f)
private theorem Names.loop {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w) (n : Nat) :
    Names k g (faceStep^[n] f) ((spin k)^[n] w) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply'] using ih.zero.one

theorem face_order {X : Family} (f : Flag X) :
    let l := RegisterGauge.orderOf (flagType f)
    (faceStep^[l] f = f) ∧ ∀ j, 0<j → j<l → faceStep^[j] f ≠ f := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
  rw [h.tag_eq]
  obtain ⟨close,least⟩ := ring_exact h.good
  constructor
  · have nm := h.loop (period f.kind w)
    rw [close] at nm
    exact nm.unique_flag h
  · intro j pos lt eq
    have nm := h.loop j
    rw [eq] at nm
    exact least j pos lt (nm.unique_row h)

theorem zero_type {X : Family} (f : Flag X) : flagType (Edge.next f)=flagType f := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
  rw [h.zero.tag_eq,h.tag_eq,tag_reflect h.good]

theorem commute02 {X : Family} (f : Flag X) :
    Edge.next (reorder (Equiv.swap 1 2) f)=reorder (Equiv.swap 1 2) (Edge.next f) := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
  exact h.two.zero.unique_flag h.zero.two

private theorem swap_facet {X : Family} (f : Flag X) : flagFacet (reorder (Equiv.swap 0 1) f)=flagFacet f := by
  have eq : flagTriple (reorder (Equiv.swap 0 1) f)=flagTriple f := by
    change {f.x,f.neighbor 1,f.neighbor 0} = {f.x,f.neighbor 0,f.neighbor 1}
    ext x
    simp only [mem_insert_iff,mem_singleton_iff]; tauto
  unfold flagFacet; rw [eq]; rfl

theorem commute13 {X : Tiling} (f : Flag X.val) :
    FacetRank.next (reorder (Equiv.swap 0 1) f)=reorder (Equiv.swap 0 1) (FacetRank.next f) := by
  apply FacetRank.deterministic (FacetRank.step _)
  have h := FacetRank.step f
  have same : Flag.incidence (reorder (Equiv.swap 0 1) f)=Flag.incidence f := FacetIncidence.ext rfl (swap_facet f)
  exact ⟨by rw [same]; exact h.cell,h.root,h.second,h.first⟩

theorem rank3_order {X : Tiling} (f : Flag X.val) :
    RegisterGauge.orderOf (flagType (FacetRank.next f)) = RegisterGauge.orderOf (flagType f) := by
  have ck : ∀ s t : Fin 7, UniversalSite.neighborCode s 0 1=UniversalSite.neighborCode t 0 1 →
      RegisterGauge.orderOf s=RegisterGauge.orderOf t := by decide +kernel
  apply ck
  have h := type_metric (FacetRank.next f) 0 1
  rw [(FacetRank.step f).first,(FacetRank.step f).second] at h
  exact_mod_cast h.symm.trans (type_metric f 0 1)

#print axioms face_order
#print axioms commute13
end Census.Geometry.Recovery.Machine
