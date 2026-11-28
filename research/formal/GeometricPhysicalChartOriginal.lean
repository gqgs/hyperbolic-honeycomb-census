import GeometricPhysicalChart
import GeometricPhysicalChartCases
import LocalLinkGraph

namespace Census.Geometry.Recovery.PhysicalChart.Raw
open Machine EdgeFan
open Census.LocalLinkTables
variable {X : Tiling} {o y z : Point} {c : Case}

theorem axis_walk (x : LocalLinkTables.Flag) (w : List (Fin 2)) :
    axis c (walk (graph c) x w)=axis c x := by
  induction w generalizing x with
  | nil => rfl
  | cons r w ih =>
    exact (ih (go c r x)).trans ((rows c x).2.2.1 r)

theorem head_eq_iff_axis_eq (m : RootLink.Mark X o (graph c)) (x v : LocalLinkTables.Flag) :
    head m x=head m v ↔ axis c x=axis c v := by
  constructor
  · intro same
    obtain ⟨w,hw⟩ := (sameHead_iff_reachable m x v).mp same
    exact (axis_walk x w).symm.trans (congrArg (axis c) hw)
  · intro same
    have reach (j : LocalLinkTables.Flag) : head m (root c (axis c j))=head m j :=
      (sameHead_iff_reachable m _ _).mpr ⟨path c j,(rows c j).2.1⟩
    exact (reach x).symm.trans ((congrArg (fun t => head m (root c t)) same).trans (reach v))

theorem allowed_iff_signature (a : Fin 30) (image : LocalLinkTables.Flag) :
    allowed c a image=true ↔ signature (graph c) image=signature (graph c) (root c a) := by
  have h := masks c ⟨profileId c image,(rows c image).2.2.2.1⟩ a
  change (mask c (profileId c image)).testBit a.val=true ↔
    trace (go c) (tag c) image 19 false image = trace (go c) (tag c) (root c a) 19 false (root c a)
  have left := (rows c image).2.2.2.2
  have right := (rows c (root c a)).2.2.2.2
  constructor
  · intro ok
    exact left.trans ((of_decide_eq_true (h.symm.trans ok)).trans right.symm)
  · intro eq
    exact h.trans (decide_eq_true (left.symm.trans (eq.trans right)))

set_option maxHeartbeats 0 in
private theorem roots_empty : ∀ (c : Case) (a : Fin 30), path c (root c a)=[] := by decide +kernel

private def atHead (m : RootLink.Mark X o (graph c)) (u : LocalLinkTables.Flag)
    (h : head m u=y) : Fiber X o y := ⟨(m.e.symm u).val,(m.e.symm u).property,h⟩

private theorem actual_row (m : RootLink.Mark X o (graph c)) (u : LocalLinkTables.Flag)
    (h : head m u=y) : row m (atHead m u h)=u := m.e.apply_symm_apply u

/-- Exactly one seed image describes every actual image flag of this directed
edge, including flags on both sides of its oriented cell gallery. -/
theorem encode (m : RootLink.Mark X o (graph c)) (C : Chart X o y z) (f : Fiber X o y) :
    ∃! image : LocalLinkTables.Flag, allowed c (axis c (row m f)) image=true ∧
      ∀ g : Fiber X o y, row m (C.flags g)=potential c image (row m g) := by
  let a := axis c (row m f)
  have atRoot : head m (root c a)=y :=
    ((sameHead_iff_reachable m _ _).mpr ⟨path c (row m f),(rows c (row m f)).2.1⟩).trans (head_row m f)
  let base := atHead m (root c a) atRoot
  have hb : row m base=root c a := actual_row m _ _
  have hits : allowed c a (row m (C.flags base))=true := by
    apply (allowed_iff_signature a (row m (C.flags base))).mpr
    rw [←hb]
    exact chart_signature m C base
  have paths (g : Fiber X o y) : walk (graph c) (row m base) (path c (row m g))=row m g := by
    have sameAxis := (head_eq_iff_axis_eq m (row m f) (row m g)).mp ((head_row m f).trans (head_row m g).symm)
    rw [hb,show a=axis c (row m g) from sameAxis]
    exact (rows c (row m g)).2.1
  refine ⟨row m (C.flags base),⟨hits,fun g => reconstruct m C base g _ (paths g)⟩,?_⟩
  intro other h
  have eq := h.2 base
  have p0 : path c (root c a)=[] := by
    exact (roots_empty c a)
  rw [hb] at eq
  simpa [potential,p0,run] using eq.symm

/-- Symmetric pairs are recorded at actual orbit labels, allowing the two
directed ends to lie in the same orbit. -/
def pairs (m : RootLink.Mark X o (graph c)) (a : Fin 30) (image : LocalLinkTables.Flag)
    (u v : State X) := ∃ t : LocalLinkTables.Flag, axis c t=a ∧
    ((RootLink.label m t=u ∧ RootLink.label m (potential c image t)=v) ∨
     (RootLink.label m t=v ∧ RootLink.label m (potential c image t)=u))

theorem encode_pairs (m : RootLink.Mark X o (graph c)) (C : Chart X o y z) (f : Fiber X o y) :
    ∃ image : LocalLinkTables.Flag, allowed c (axis c (row m f)) image=true ∧
      ∀ u v, EdgeFan.pairs C u v ↔ pairs m (axis c (row m f)) image u v := by
  obtain ⟨image,⟨ok,h⟩,_⟩ := encode m C f
  refine ⟨image,ok,?_⟩
  intro u v
  have same (g : Fiber X o y) := (head_eq_iff_axis_eq m (row m g) (row m f)).mp
    ((head_row m g).trans (head_row m f).symm)
  have lab {p : Point} (g : Fiber X o p) : RootLink.label m (row m g)=project g.val := RootLink.label_e m (rooted g)
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨row m g,same g,?_⟩
    rwa [←h,lab,lab]
  · rintro ⟨t,ht,hv⟩
    have atY := ((head_eq_iff_axis_eq m t (row m f)).mpr ht).trans (head_row m f)
    let g := atHead m t atY
    have eq : row m g=t := actual_row m t atY
    have eq2 : row m (C.flags g)=potential c image t := (h g).trans (congrArg (potential c image) eq)
    refine ⟨g,?_⟩
    rwa [←eq2,←eq,lab,lab] at hv

#print axioms head_eq_iff_axis_eq
#print axioms encode
#print axioms encode_pairs
end Census.Geometry.Recovery.PhysicalChart.Raw
