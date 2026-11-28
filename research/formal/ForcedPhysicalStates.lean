import ForcedPhysicalOriginal
import WaterFlagOrbits

namespace Census.Geometry.Recovery.ForcedPhysical
open Machine SiteSphere.ArchiveLink EndpointLanguage EndpointLanguage.Ten
open LocalLinkTables

/-- Observations at three ordered corners of the same edge fan. -/
private def probe (c : Case) (x : LocalLinkTables.Flag) : Fin 7 × Fin 7 × Fin 7 :=
  let s := LocalLinkTables.step c
  let t := LocalLinkTables.tag c
  (t x,t (s 2 (s 1 (s 2 x))),t (s 2 (s 1 x)))

private theorem witnesses : ∀ (c : Case) (i j : Fin (forcedLower c)),
    probe c (forcedWitness c i)=probe c (forcedWitness c j) → i=j := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 0 in
  decide +kernel

/-- The three probes bound the number of *actual ambient flag orbits* in
all six classes, without computing the local or ambient automorphism group. -/
theorem state_lower {X : Tiling} {o : Point} {c : Case} (ho : site X.val o) (h : IsClass X o c) :
    forcedLower c ≤ Nat.card (State X) := by
  obtain ⟨m⟩ := mark_of_class h
  have st (r : Fin 3) (x : LocalLinkTables.Flag) :
      RootLink.label m (LocalLinkTables.step c r x)=rank X r.succ (RootLink.label m x) :=
    RootLink.intertwine m ho r (Quotient.mk _ x)
  have eq_step {x y : LocalLinkTables.Flag} (r : Fin 3) (e : RootLink.label m x=RootLink.label m y) :
      RootLink.label m (LocalLinkTables.step c r x)=RootLink.label m (LocalLinkTables.step c r y) := by
    rw [st,st,e]
  have eq_tag {x y : LocalLinkTables.Flag} (e : RootLink.label m x=RootLink.label m y) :
      LocalLinkTables.tag c x=LocalLinkTables.tag c y :=
    (RootLink.typed m x).trans ((congrArg typeAt e).trans (RootLink.typed m y).symm)
  let f (i : Fin (forcedLower c)) := RootLink.label m (forcedWitness c i)
  have inj : Function.Injective f := by
    intro i j eq
    apply witnesses c
    exact Prod.ext (eq_tag eq) (Prod.ext (eq_tag (eq_step 2 (eq_step 1 (eq_step 2 eq))))
      (eq_tag (eq_step 2 (eq_step 1 eq))))
  letI : Finite (State X) := (Nat.card_pos_iff.mp (state_card X).1).2
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem class_of_seven {X : Tiling} {o : Point} (ho : site X.val o) (size : Nat.card (State X) ≤ 7) :
    IsClass X o 4 := by
  obtain ⟨c,h,_⟩ := unique_class ho
  have small := (state_lower ho h).trans size
  have tab : ∀ c : Case, forcedLower c ≤ 7 → c=4 := by decide +kernel
  exact (tab c small) ▸ h

theorem classes_of_fourteen {X : Tiling} {o : Point} (ho : site X.val o) (size : Nat.card (State X) ≤ 14) :
    IsClass X o 4 ∨ IsClass X o 5 := by
  obtain ⟨c,h,_⟩ := unique_class ho
  have small := (state_lower ho h).trans size
  have tab : ∀ c : Case, forcedLower c ≤ 14 → c=4 ∨ c=5 := by decide +kernel
  rcases tab c small with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

private theorem named_bound (i : Fin 10) : Nat.card (State (T i)) ≤ (input i).p.n := by
  let I := input i
  have onto := namedClass_onto I.hp I.accept I.global.1 I.global.2
  exact (Nat.card_le_card_of_surjective _ onto).trans_eq (Nat.card_fin _)

theorem named_waterman_class {o : Point} (ho : site (T 8).val o) : IsClass (T 8) o 4 :=
  class_of_seven ho (named_bound 8)

theorem named_alternating_class {o : Point} (ho : site (T 9).val o) : IsClass (T 9) o 5 := by
  rcases classes_of_fourteen ho (named_bound 9) with water | alt
  · exact False.elim ((different_tilings (i:=8) (j:=9) (by decide)) (Geometry.ambient.symm (waterman ho water)))
  · exact alt

/-- The independent lattice construction of the Waterman honeycomb gives
the same ambient class as the seven-state archived register. -/
theorem waterman_lattice : Geometry.ambient.r Waterman.watermanTiling (T 8) := by
  obtain ⟨o,ho⟩ := site_exists Waterman.watermanTiling
  apply waterman ho (class_of_seven ho ?_)
  exact (Nat.card_congr Waterman.geometricFlagIndex).trans (Nat.card_fin 7) |>.le

theorem waterman_lattice_of_class {X : Tiling} {o : Point} (ho : site X.val o) (h : IsClass X o 4) :
    Geometry.ambient.r X Waterman.watermanTiling :=
  Geometry.ambient.trans (waterman ho h) (Geometry.ambient.symm waterman_lattice)

#print axioms state_lower
#print axioms named_waterman_class
#print axioms named_alternating_class
#print axioms waterman_lattice_of_class
end Census.Geometry.Recovery.ForcedPhysical
