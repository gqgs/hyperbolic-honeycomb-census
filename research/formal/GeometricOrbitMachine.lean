import GeometricMachineSquares
import GeometricCellGraph
import GeometricFlagStabilizer

/-! The finite machine intrinsically recovered from any eligible tiling.
Rank words may have a smaller period after quotient by the full symmetry
group, so the period laws on this quotient give returns. -/
namespace Census.Geometry.Recovery.Machine
open Set
abbrev State (X : Tiling) := Quotient (flagOrbits X.val)
def project {X : Tiling} (f : Flag X.val) : State X := Quotient.mk _ f
noncomputable def typeAt {X : Tiling} : State X → Fin 7 := Quotient.lift flagType (by
  rintro f h ⟨g,_,m⟩
  exact type_invariant m.2.2.2)
noncomputable def move {X : Tiling} (r : Fin 4) (f : Flag X.val) : Flag X.val :=
  Fin.cases (Edge.next f) (Fin.cases (reorder (Equiv.swap 0 1) f)
    (Fin.cases (reorder (Equiv.swap 1 2) f) (fun _ => FacetRank.next f))) r
noncomputable def rank (X : Tiling) (r : Fin 4) : Equiv.Perm (State X) :=
  Fin.cases Edge.rankZero (Fin.cases (orbitRank (Equiv.swap 0 1))
    (Fin.cases (orbitRank (Equiv.swap 1 2)) (fun _ => FacetRank.rankThree X))) r

theorem projects {X : Tiling} (r : Fin 4) (f : Flag X.val) : rank X r (project f)=project (move r f) := by
  fin_cases r <;> rfl

theorem move_involutive {X : Tiling} (r : Fin 4) : Function.Involutive (move (X:=X) r) := by
  intro f
  fin_cases r
  · exact Edge.involution f
  · obtain ⟨g,copy,_,_⟩ := f.cornerFrame
    obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
    exact h.one.one.unique_flag h
  · obtain ⟨g,copy,_,_⟩ := f.cornerFrame
    obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
    exact h.two.two.unique_flag h
  · exact FacetRank.involution f

theorem involutive (X : Tiling) (r : Fin 4) : Function.Involutive (rank X r) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ f => change rank X r (rank X r (project f))=project f; rw [projects,projects,move_involutive r]

theorem commute (X : Tiling) (i j : Fin 4) (far : i.val+1<j.val) :
    Function.Commute (rank X i) (rank X j) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ f =>
    change rank X i (rank X j (project f))=rank X j (rank X i (project f))
    simp only [projects]
    apply congrArg project
    have cases : ∀ i j : Fin 4, i.val+1<j.val → ((i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=1 ∧ j=3)) := by decide
    rcases cases i j far with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact commute02 f
    · exact (commute03 f).symm
    · exact (commute13 f).symm

theorem cycles12 {X : Tiling} (f : Flag X.val) :
    let t := fun h : Flag X.val => move 2 (move 1 h)
    t^[3] f=f ∧ t f≠f ∧ t (t f)≠f := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
  refine ⟨h.one.two.one.two.one.two.unique_flag h,?_,?_⟩
  · intro e; exact (by decide : (1:Fin 3)≠0) (f.separate (congrArg (fun s => s.neighbor 0) e))
  · intro e; exact (by decide : (2:Fin 3)≠0) (f.separate (congrArg (fun s => s.neighbor 0) e))

theorem period12 (X : Tiling) (q : State X) :
    (fun s => rank X 2 (rank X 1 s))^[3] q=q := by
  induction q using Quotient.inductionOn with
  | _ f =>
    change rank X 2 (rank X 1 (rank X 2 (rank X 1 (rank X 2 (rank X 1 (project f))))))=project f
    simp only [projects]
    exact congrArg project (cycles12 f).1

theorem period01 (X : Tiling) (q : State X) :
    (fun s => rank X 1 (rank X 0 s))^[RegisterGauge.orderOf (typeAt q)] q=q := by
  induction q using Quotient.inductionOn with
  | _ f =>
    have join : Function.Semiconj project (faceStep (X:=X.val)) (fun s => rank X 1 (rank X 0 s)) := by
      intro h; change project (faceStep h)=rank X 1 (rank X 0 (project h)); rw [projects,projects]; rfl
    exact ((join.iterate_right _).eq f).symm.trans (congrArg project (face_order f).1)

theorem site_exists (X : Tiling) : ∃ o, site X.val o := by
  obtain ⟨C,hC,_⟩ := X.property.covers origin
  obtain ⟨k,p,hp⟩ := cellHasCorner X hC
  exact ⟨p,C,hC,k,hp⟩

theorem state_card (X : Tiling) : 0<Nat.card (State X) ∧ Nat.card (State X) ∣ 336 := by
  obtain ⟨o,ho⟩ := site_exists X
  have h := state_count X o ho
  exact ⟨by by_contra! n; rw [show Nat.card (State X)=0 by omega,zero_mul] at h; contradiction,_,h.symm⟩

noncomputable def numbering (X : Tiling) : State X ≃ Fin (Nat.card (State X)) :=
  letI : Finite (State X) := (Nat.card_pos_iff.mp (state_card X).1).2
  Finite.equivFin _

#print axioms numbering
#print axioms commute
#print axioms period01
end Census.Geometry.Recovery.Machine
