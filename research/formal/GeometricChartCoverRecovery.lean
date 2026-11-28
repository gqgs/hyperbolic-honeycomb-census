import GeometricSelectorComparison
import EndpointPartition

namespace Census.Geometry.Recovery.SelectorRecovery
open Machine EndpointRegister EndpointClassification EndpointPartition RegisterGauge UniversalCell

/-- A labeling onto the original table states. Its fibers need not be
singletons. The three site ranks and the metric data are read from the table. -/
structure LocalLabels (X : Tiling) (p : Problem) where
  code : State X → Fin p.n
  onto : Function.Surjective code
  one : ∀ z, slot p.s₁ (code z)=(code (rank X 1 z)).val
  two : ∀ z, slot p.s₂ (code z)=(code (rank X 2 z)).val
  three : ∀ z, slot p.s₃ (code z)=(code (rank X 3 z)).val
  tag : ∀ z, slot p.tags (code z)=(typeAt z).val
  order : ∀ z, slot p.orders (code z)=RegisterGauge.orderOf (typeAt z)

namespace LocalLabels
variable {X : Tiling} {p : Problem} (D : LocalLabels X p)
private def opt (p : Problem) (i : Nat) := p.options[i]?.getD default

/-- Each selected chart agrees on every active lane with the physical
endpoint. Words on inactive lanes are controlled separately by table cleanliness. -/
def Fits (ids : List Nat) := ∀ i∈ids, ∀ z : State X, active p (D.code z) i=true →
    slot (opt p i).value (D.code z)=(D.code (rank X 0 z)).val

private theorem installs {ids : List Nat} (part : Partition p ids) (clean : PositiveSearch.clean p=true)
    (fit : D.Fits ids) {out : List Nat} (perm : ids.Perm out) {e : Nat} (build : assembled p out=some e) :
    ∀ z, slot e (D.code z)=(D.code (rank X 0 z)).val := by
  intro z
  have one : (ids.filter (active p (D.code z))).length=1 := by
    rw [←List.countP_eq_length_filter,part.count]
    simp [(D.code z).isLt]
  obtain ⟨i,only⟩ := List.length_eq_one_iff.mp one
  obtain ⟨mem,bit⟩ := List.mem_filter.mp (show i ∈ ids.filter (active p (D.code z)) by simp [only])
  have bound := part.bounds i mem
  have entry : p.options[i]?=some (opt p i) := by simp [opt,bound]
  exact (PositiveSearch.installed_lane clean build (perm.mem_iff.mp mem) (D.code z).isLt entry bit).trans
    (fit i mem z bit)

private theorem end_ok {e : Nat} (zero : ∀ z, slot e (D.code z)=(D.code (rank X 0 z)).val) :
    validEnd p e=true := by
  have cycle (n) (z : State X) : Census.walk p e n (D.code z)=
      (D.code ((fun q => rank X 1 (rank X 0 q))^[n] z)).val := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [Census.walk,step,zero,D.one,ih,Function.iterate_succ_apply]
  have same (z : State X) : typeAt (rank X 0 z)=typeAt z := by
    induction z using Quotient.inductionOn with | _ f => exact zero_type f
  apply List.all_eq_true.mpr
  intro x hx
  let y : Fin p.n := ⟨x,List.mem_range.mp hx⟩
  obtain ⟨z,hz⟩ := D.onto y
  change (decide (slot e y<p.n) && (slot e (slot e y)==y.val) &&
    (slot p.tags y == slot p.tags (slot e y)) &&
    (slot e (slot p.s₂ y) == slot p.s₂ (slot e y)) &&
    (slot e (slot p.s₃ y) == slot p.s₃ (slot e y)) &&
    (Census.walk p e (slot p.orders y) y==y.val))=true
  rw [←hz]
  simp only [zero,D.two,D.three,D.order,D.tag,cycle,period01,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨(D.code (rank X 0 z)).isLt,congrArg (fun t => (D.code t).val) (involutive X 0 z)⟩,congrArg Fin.val (same z).symm⟩,
      congrArg (fun t => (D.code t).val) (commute X 0 2 (by decide) z)⟩,
      congrArg (fun t => (D.code t).val) (commute X 0 3 (by decide) z)⟩,trivial⟩

/-- An unordered exact cover by compatible actual chart IDs produces a
member of the original selector output, with its complete endpoint action. -/
theorem selection {ids : List Nat} (layout : Layout p) (clean : PositiveSearch.clean p=true)
    (part : Partition p ids) (nd : ids.Nodup) (fit : D.Fits ids) :
    ∃ out ∈ fullSolutions p, ids.Perm out ∧ ∃ e, assembled p out=some e ∧
      ∀ z, slot e (D.code z)=(D.code (rank X 0 z)).val := by
  obtain ⟨out,member,perm⟩ := normalize layout ids part nd
  obtain ⟨e,build⟩ := assembly_of p out (part.perm perm)
  have zero := D.installs part clean fit perm build
  exact ⟨out,List.mem_filter.mpr ⟨member,by simpa [valid,build] using D.end_ok zero⟩,perm,e,build,zero⟩

private theorem ordered_same {e : Nat} (a : Accepted p e) (zero : ∀ z, slot e (D.code z)=(D.code (rank X 0 z)).val)
    (z : State X) : EndpointLanguage.Same (packed_accepted X p) a (numbering X z) (D.code z) := by
  have follows (r : Fin 4) (q : State X) : a.rank r (D.code q)=D.code (rank X r q) := by
    apply Fin.ext
    fin_cases r
    · exact zero q
    · exact D.one q
    · exact D.two q
    · exact D.three q
  intro w
  induction w generalizing z with
  | nil =>
    apply Fin.ext
    change slot (recovered X p).tags (numbering X z) % 7=slot p.tags (D.code z)%7
    rw [read_tag,D.tag]
    simp [namedType]
  | cons r w ih =>
    change stateType (run _ ((packed_accepted X p).rank r (numbering X z)) w)=
      stateType (run _ (a.rank r (D.code z)) w)
    rw [rank_conjugacy,follows,ih]

/-- The recovered original presentation gives the actual ambient isometry
class of the eligible input, even if its supplied labeling folds states. -/
theorem presentation {ids : List Nat} (hp : p∈suppliedTables) (layout : Layout p)
    (clean : PositiveSearch.clean p=true) (part : Partition p ids) (nd : ids.Nodup) (fit : D.Fits ids)
    (f : Flag X.val) : ∃ s : Presentation, ambient.r X s.realized := by
  obtain ⟨out,member,_,e,build,zero⟩ := D.selection layout clean part nd fit
  obtain ⟨t,ht⟩ := List.mem_iff_get.mp hp
  subst p
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp member
  subst out
  let s : Presentation := ⟨t,j,D.code (project f)⟩
  have he : s.word=e := congrArg (fun a : Option Nat => a.getD 0) build
  subst e
  refine ⟨s,(Gallery.selector_test s.table f s).mp ?_⟩
  have h := D.ordered_same s.accepted zero (project f)
  have ex : ∃ k, EndpointLanguage.Same (packed_accepted X s.table) s.accepted (Gallery.index f) k :=
    ⟨D.code (project f),h⟩
  simpa [EndpointLanguage.compareRoots,List.any_eq_true,EndpointLanguage.sameRoot_iff] using ex

#print axioms selection
#print axioms presentation
end LocalLabels
end Census.Geometry.Recovery.SelectorRecovery
