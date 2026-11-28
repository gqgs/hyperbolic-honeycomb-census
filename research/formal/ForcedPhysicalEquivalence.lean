import ForcedPhysicalStates

namespace Census.Geometry.Recovery.ForcedPhysical
open Machine EndpointLanguage.Ten SiteSphere.ArchiveLink

/-- Two source flags have the same physical orbit exactly when their rooted
metric languages agree, now allowing the ambient motion to be arbitrary. -/
private theorem state_iff {X : Tiling} (f h : Flag X.val) :
    project f=project h ↔ Gallery.Same f h := by
  rw [Gallery.rooted_iff]
  constructor
  · intro eq
    obtain ⟨g,gm,hk,hc,hx,hn⟩ := (@Quotient.exact _ (flagOrbits X.val) _ _ eq)
    exact ⟨g,gm,⟨hk,hc,hx,hn⟩⟩
  · rintro ⟨g,gm,h⟩
    exact Quotient.sound ⟨g,gm,h.kind,h.cell,h.root,h.tips⟩

private theorem monotone {X Y : Tiling} (h : Geometry.ambient.r X Y) :
    Nat.card (State X) ≤ Nat.card (State Y) := by
  obtain ⟨g,m⟩ := h
  let F (q : State X) : State Y := project (mapsFlag g m q.out)
  have hi : Function.Injective F := by
    intro a b eq
    have obs := (state_iff _ _).mp eq
    have eq' : project a.out=project b.out := (state_iff _ _).mpr (fun w =>
      (Gallery.motion_same g m a.out w).trans ((obs w).trans (Gallery.motion_same g m b.out w).symm))
    exact a.out_eq.symm.trans (eq'.trans b.out_eq)
  letI : Finite (State Y) := (Nat.card_pos_iff.mp (state_card Y).1).2
  exact Nat.card_le_card_of_injective F hi

theorem state_count_invariant {X Y : Tiling} (h : Geometry.ambient.r X Y) :
    Nat.card (State X)=Nat.card (State Y) := Nat.le_antisymm (monotone h) (monotone (Geometry.ambient.symm h))

private theorem named_bound (i : Fin 10) : Nat.card (State (T i)) ≤ (input i).p.n :=
  (Nat.card_le_card_of_surjective _ (EndpointLanguage.namedClass_onto (input i).hp (input i).accept
    (input i).global.1 (input i).global.2)).trans_eq (Nat.card_fin _)

theorem waterman_iff {X : Tiling} {o : Point} (ho : site X.val o) :
    IsClass X o 4 ↔ Geometry.ambient.r X (T 8) := by
  refine ⟨waterman ho,fun h => class_of_seven ho ?_⟩
  exact (monotone h).trans (named_bound 8)

theorem alternating_iff {X : Tiling} {o : Point} (ho : site X.val o) :
    IsClass X o 5 ↔ Geometry.ambient.r X (T 9) := by
  refine ⟨alternating ho,fun h => ?_⟩
  rcases classes_of_fourteen ho ((monotone h).trans (show Nat.card (State (T 9)) ≤ 14 from named_bound 9)) with water | alt
  · exact False.elim ((different_tilings (i:=8) (j:=9) (by decide))
      (Geometry.ambient.trans (Geometry.ambient.symm (waterman ho water)) h))
  · exact alt

#print axioms state_count_invariant
#print axioms waterman_iff
#print axioms alternating_iff
end Census.Geometry.Recovery.ForcedPhysical
