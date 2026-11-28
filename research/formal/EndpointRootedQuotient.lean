import EndpointRootedOrbits

/-! Minimizing the named states by equality of rooted type languages recovers
the full ambient orbit machine, including its four ranks. -/
namespace Census.EndpointLanguage
open Geometry Geometry.Recovery Geometry.Recovery.Machine RegisterGauge RegisterMarks
open UniversalSite UniversalCell EndpointRegister EndpointContinuation FlagDevelopment.Models
variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}

private theorem finishState (u : (system hp a).Lift q) (w : List (Fin 4)) :
    (finish u w).val.1=run a.rank u.val.1 w := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih => exact ih _

private theorem reachesState (q i : Fin p.n) : ∃ u : (system hp a).Lift q, u.val.1=i := by
  obtain ⟨w,_,h⟩ := connected hp a q i
  exact ⟨finish ((system hp a).base q) w,(finishState hp a _ w).trans h⟩

noncomputable def chosen (q i : Fin p.n) := (reachesState hp a q i).choose
theorem chosen_state (q i : Fin p.n) : (chosen hp a q i).val.1=i := (reachesState hp a q i).choose_spec

noncomputable def namedClass (elig : Eligible (family hp a q)) (i : Fin p.n) : State ⟨_,elig⟩ :=
  project (physicalFlag hp a (chosen hp a q i))

theorem namedClass_eq (d : Develops hp a q) (elig : Eligible (family hp a q)) (i j : Fin p.n) :
    namedClass hp a elig i=namedClass hp a elig j ↔ Same a a i j := by
  have h := (rooted_class_iff hp a d elig (chosen hp a q i) (chosen hp a q j)).symm
  rwa [chosen_state,chosen_state] at h

theorem namedClass_lift (d : Develops hp a q) (elig : Eligible (family hp a q))
    (u : (system hp a).Lift q) : namedClass hp a elig u.val.1=project (X:=⟨_,elig⟩) (physicalFlag hp a u) := by
  apply (rooted_class_iff hp a d elig _ _).mp
  rw [chosen_state]
  exact (rootedRelation a).refl _

theorem namedClass_onto (d : Develops hp a q) (elig : Eligible (family hp a q)) :
    Function.Surjective (namedClass hp a elig) := by
  intro s
  induction s using Quotient.inductionOn with | _ f =>
    obtain ⟨u,rfl⟩ := physicalFlag_surjective hp a f
    exact ⟨_,namedClass_lift hp a d elig u⟩

noncomputable def orbitEquiv (d : Develops hp a q) (elig : Eligible (family hp a q)) :
    Quotient (rootedRelation a) ≃ State ⟨_,elig⟩ := by
  let f : Quotient (rootedRelation a) → State ⟨_,elig⟩ := Quotient.lift (namedClass hp a elig) (fun i j h => (namedClass_eq hp a d elig i j).mpr h)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ i =>
      induction y using Quotient.inductionOn with | _ j =>
        exact fun h => Quotient.sound ((namedClass_eq hp a d elig i j).mp h)
  · intro s
    obtain ⟨i,h⟩ := namedClass_onto hp a d elig s
    exact ⟨Quotient.mk _ i,h⟩

def langRank (r : Fin 4) : Quotient (rootedRelation a) → Quotient (rootedRelation a) :=
  Quotient.map (a.rank r) (fun _ _ h w => h (r::w))

theorem namedClass_rank (d : Develops hp a q) (elig : Eligible (family hp a q)) (r : Fin 4) (i : Fin p.n) :
    namedClass hp a elig (a.rank r i)=rank ⟨_,elig⟩ r (namedClass hp a elig i) := by
  let X : Tiling := ⟨_,elig⟩
  let u := chosen hp a q i
  have hi : u.val.1=i := chosen_state hp a q i
  have h := namedClass_lift hp a d elig ((system hp a).rank q r u)
  change namedClass hp a elig (a.rank r u.val.1)=project (X:=X) _ at h
  rw [hi,intrinsic_moves hp a d elig] at h
  have step (f : Geometry.Flag X.val) : physicalRank X r f=move (X:=X) r f := by
    fin_cases r <;> rfl
  exact h.trans ((congrArg (project (X:=X)) (step _)).trans (projects r _).symm)

theorem orbitEquiv_rank (d : Develops hp a q) (elig : Eligible (family hp a q)) (r : Fin 4)
    (s : Quotient (rootedRelation a)) :
    orbitEquiv hp a d elig (langRank a r s)=rank ⟨_,elig⟩ r (orbitEquiv hp a d elig s) := by
  induction s using Quotient.inductionOn with | _ i => exact namedClass_rank hp a d elig r i

def langType : Quotient (rootedRelation a) → Fin 7 :=
  Quotient.lift stateType (fun _ _ h => h [])

theorem orbitEquiv_type (d : Develops hp a q) (elig : Eligible (family hp a q))
    (s : Quotient (rootedRelation a)) : typeAt (orbitEquiv hp a d elig s)=langType a s := by
  induction s using Quotient.inductionOn with
  | _ i =>
    let u := chosen hp a q i
    let f := physicalFlag hp a u
    have obs : Signature f (stateType u.val.1) := by
      intro j k
      rw [show f=physicalFlag hp a u from rfl,ordered_neighbor_metric]
      ring
    change flagType f=stateType i
    exact ((typed f).choose_spec.2 _ obs).symm.trans (congrArg stateType (chosen_state hp a q i))

/-- A two-coloring on the named graph also has to be constant on the
fibers of the rooted language; only then does it color the full orbit graph. -/
theorem bipartite_iff_named (d : Develops hp a q) (elig : Eligible (family hp a q)) :
    Bipartite ⟨_,elig⟩ ↔ ∃ c : Fin p.n → Bool, Alternates a.rank c ∧ ∀ i j, Same a a i j → c i=c j := by
  constructor
  · rintro ⟨C,flip⟩
    refine ⟨fun i => C (namedClass hp a elig i),fun r i => ?_,fun i j h => congrArg C ((namedClass_eq hp a d elig i j).mpr h)⟩
    exact (congrArg C (namedClass_rank hp a d elig r i)).trans (flip r _)
  · rintro ⟨c,flip,fiber⟩
    let E := orbitEquiv hp a d elig
    let C : Quotient (rootedRelation a) → Bool := Quotient.lift c fiber
    refine ⟨fun t => C (E.symm t),?_⟩
    intro r t
    obtain ⟨s,rfl⟩ := E.surjective t
    have h : E (langRank a r s)=rank ⟨_,elig⟩ r (E s) := orbitEquiv_rank hp a d elig r s
    change C (E.symm (rank ⟨_,elig⟩ r (E s)))= !(C (E.symm (E s)))
    rw [←h,E.symm_apply_apply,E.symm_apply_apply]
    induction s using Quotient.inductionOn with | _ i => exact flip r i

#print axioms orbitEquiv
#print axioms orbitEquiv_rank
#print axioms orbitEquiv_type
#print axioms bipartite_iff_named
end Census.EndpointLanguage
