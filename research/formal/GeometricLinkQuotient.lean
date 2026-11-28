import GeometricLinkAction

/-! Quotienting the flags of a marked link by the actual subgroup recovers
the full-symmetry flag states with all three site ranks and metric types. -/
namespace Census.Geometry.Recovery.RootLink
open Machine
variable {X : Tiling} {o : Point} {L : Type*} {G : Graph L}

def orbits (H : Subgroup (Equiv.Perm L)) : Setoid L where
  r x y := ∃ a∈H, a x=y
  iseqv := ⟨fun _ => ⟨1,H.one_mem,rfl⟩,
    by rintro x y ⟨a,h,rfl⟩; exact ⟨a⁻¹,H.inv_mem h,a.symm_apply_apply _⟩,
    by rintro x y z ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩; exact ⟨b*a,H.mul_mem hb ha,rfl⟩⟩

theorem same_state (m : Mark X o G) (x y : L) :
    label m x=label m y ↔ (orbits (ambient m)).r x y := by
  constructor
  · intro h
    obtain ⟨g,p⟩ := (label_eq_iff_motion m x y).mp h
    exact ⟨induced m g,induced_ambient m g,p⟩
  · rintro ⟨a,ha,rfl⟩
    exact (ha.2 _).symm

noncomputable def states (m : Mark X o G) (ho : site X.val o) :
    Quotient (orbits (ambient m)) ≃ State X := by
  let proj := Quotient.lift (label m) (fun x y h => (same_state m x y).mpr h)
  apply Equiv.ofBijective proj
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
        exact fun h => Quotient.sound ((same_state m x y).mp h)
  · intro z
    obtain ⟨u,hu⟩ := root_rep X ho z
    exact ⟨Quotient.mk _ (m.e u),(label_e m u).trans hu⟩

theorem states_mk (m : Mark X o G) (ho : site X.val o) (x : L) :
    states m ho (Quotient.mk _ x)=label m x := rfl

theorem typed (m : Mark X o G) (x : L) : G.tag x=typeAt (label m x) := by
  obtain ⟨u,rfl⟩ := m.e.surjective x
  rw [label_e]
  exact m.tags u

def quotientRank (m : Mark X o G) (r : Fin 3) :
    Quotient (orbits (ambient m)) → Quotient (orbits (ambient m)) :=
  Quotient.map (G.step r) (by
    rintro x y ⟨a,h,rfl⟩
    exact ⟨a,h,h.1.1 r x⟩)

theorem intertwine (m : Mark X o G) (ho : site X.val o) (r : Fin 3)
    (q : Quotient (orbits (ambient m))) :
    states m ho (quotientRank m r q)=rank X r.succ (states m ho q) := by
  induction q using Quotient.inductionOn with | _ x =>
    obtain ⟨u,rfl⟩ := m.e.surjective x
    change label m (G.step r (m.e u))=rank X r.succ (label m (m.e u))
    rw [←m.steps,label_e,label_e,projects,siteMove_val]

/-- On each full typed-automorphism orbit, the quotient states are right
cosets H*a. The base flag may be chosen separately for each orbit. -/
theorem coset_test (m : Mark X o G) (x : L) {a b : Equiv.Perm L}
    (ha : a∈Aut G) (hb : b∈Aut G) :
    label m (a x)=label m (b x) ↔ b*a⁻¹ ∈ ambient m := by
  constructor
  · intro eq
    obtain ⟨c,hc,hit⟩ := (same_state m _ _).mp eq
    have e : c*a=b := eval_rigid m x ((Aut G).mul_mem hc.1 ha) hb hit
    rwa [←e,mul_inv_cancel_right]
  · intro hc
    apply (same_state m _ _).mpr
    exact ⟨b*a⁻¹,hc,by simp⟩

noncomputable def stabilizerEquiv (m : Mark X o G) (x : L) :
    Stabilizer X.val o ≃ ambient m := by
  let f (g : Stabilizer X.val o) : ambient m := ⟨induced m g,induced_ambient m g⟩
  apply Equiv.ofBijective f
  constructor
  · intro g h eq
    have same := congrArg Subtype.val eq
    obtain ⟨_,mG,u⟩ := (ambient_iff_motion m x (induced m h)).mp (induced_ambient m h)
    exact (u g same).trans (u h rfl).symm
  · intro ⟨a,h⟩
    obtain ⟨g,eq,_⟩ := (ambient_iff_motion m x a).mp h
    exact ⟨g,Subtype.ext eq⟩

theorem cardinality (m : Mark X o G) (ho : site X.val o) (x : L) :
    Nat.card (Quotient (orbits (ambient m))) * Nat.card (ambient m)=336 := by
  rw [Nat.card_congr (states m ho),←Nat.card_congr (stabilizerEquiv m x)]
  exact state_count X o ho

#print axioms states
#print axioms intertwine
#print axioms coset_test
#print axioms cardinality
end Census.Geometry.Recovery.RootLink
