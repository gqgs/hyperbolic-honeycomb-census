import LocalQuotientCheck
import LocalLinkGraph
import GeometricLinkQuotient
import GeometricChartCoverRecovery

namespace Census.LocalQuotient
open LocalLinkTables Geometry Geometry.Recovery Geometry.Recovery.Machine
open Geometry.Recovery.SelectorRecovery

/-- Every genuine stabilizer permutation belongs to the selected archive mask.
The archive mask may be larger. -/
def ContainsAmbient {X : Tiling} {o : Point} {c : Case}
    (M : RootLink.Mark X o (graph c)) (m : Nat) : Prop :=
  ∀ a∈RootLink.ambient M, ∃ i : Fin (LocalLinkTables.order c), m.testBit i.val=true ∧
    ∀ x, a x=LocalLinkTables.action c i.val x

/-- Descent to true ambient flag states has the displayed evaluation rule at every
root flag, and reads the original table lanes, orders and metric types. -/
theorem mark_descent {X : Tiling} {o : Point} {c : Case} {m : Nat} {p : Problem}
    (M : RootLink.Mark X o (graph c)) (ho : site X.val o)
    (D : Certificate c m p) (ambient : ContainsAmbient M m) :
    ∃ T : LocalLabels X p, ∀ x, T.code (RootLink.label M x)=D.label x := by
  let quotient := Quotient.lift (s:=RootLink.orbits (RootLink.ambient M)) D.label (by
    rintro x y ⟨a,ha,eq⟩
    obtain ⟨i,hi,act⟩ := ambient a ha
    exact (D.fiber x y).mpr ⟨i,hi,(act x).symm.trans eq⟩)
  let code (z : State X) := quotient ((RootLink.states M ho).symm z)
  have read (x : LocalLinkTables.Flag) : code (RootLink.label M x)=D.label x := by
    change quotient ((RootLink.states M ho).symm (RootLink.label M x))=_
    rw [←RootLink.states_mk M ho x,Equiv.symm_apply_apply]
    rfl
  have all : Function.Surjective (RootLink.label M) := by
    intro z
    obtain ⟨u,hu⟩ := root_rep X ho z
    exact ⟨M.e u,(RootLink.label_e M u).trans hu⟩
  have ranks (x : LocalLinkTables.Flag) (r : Fin 3) :
      rank X r.succ (RootLink.label M x)=RootLink.label M (LocalLinkTables.step c r x) :=
    (RootLink.intertwine M ho r (Quotient.mk _ x)).symm
  have f (r : Fin 3) (z : State X) : ∃ x : LocalLinkTables.Flag,
      z=RootLink.label M x ∧ code (rank X r.succ z)=D.label (LocalLinkTables.step c r x) := by
    obtain ⟨x,rfl⟩ := all z
    exact ⟨x,rfl,(congrArg code (ranks x r)).trans (read _)⟩
  refine ⟨⟨code,?_,?_,?_,?_,?_,?_⟩,read⟩
  · intro j
    obtain ⟨x,rfl⟩ := D.onto j
    exact ⟨RootLink.label M x,read x⟩
  · intro z
    obtain ⟨x,rfl,h⟩ := f 0 z
    rw [read]
    exact (D.one x).trans (congrArg Fin.val h.symm)
  · intro z
    obtain ⟨x,rfl,h⟩ := f 1 z
    rw [read]
    exact (D.two x).trans (congrArg Fin.val h.symm)
  · intro z
    obtain ⟨x,rfl,h⟩ := f 2 z
    rw [read]
    exact (D.three x).trans (congrArg Fin.val h.symm)
  · intro z
    obtain ⟨x,rfl⟩ := all z
    rw [read,←RootLink.typed M x]; exact D.tag x
  · intro z
    obtain ⟨x,rfl⟩ := all z
    rw [read,←RootLink.typed M x]; exact D.order x

/-- When the mask is also contained in the true stabilizer, the descended table
has exactly one lane for each true global flag state. -/
theorem label_injective {X : Tiling} {o : Point} {c : Case} {m : Nat} {p : Problem}
    (M : RootLink.Mark X o (graph c)) (ho : site X.val o) (D : Certificate c m p)
    (T : LocalLabels X p) (read : ∀ x, T.code (RootLink.label M x)=D.label x)
    (actual : ∀ i : Fin (LocalLinkTables.order c), m.testBit i.val=true →
      ∃ a∈RootLink.ambient M, ∀ x, a x=LocalLinkTables.action c i.val x) :
    Function.Injective T.code := by
  intro z w eq
  obtain ⟨u,rfl⟩ := root_rep X ho z
  obtain ⟨v,rfl⟩ := root_rep X ho w
  rw [←RootLink.label_e M u,←RootLink.label_e M v] at eq ⊢
  rw [read,read] at eq
  obtain ⟨i,hi,hit⟩ := (D.fiber _ _).mp eq
  obtain ⟨a,ha,act⟩ := actual i hi
  exact (RootLink.same_state M _ _).mpr ⟨a,ha,(act _).trans hit⟩

#print axioms label_injective
#print axioms mark_descent
end Census.LocalQuotient
