import GeometricLinkQuotient
import GeometricGalleryCongruence

/-! A short colored edge-fan observation can force rank zero on a quotient of
the marked link even when the actual vertex stabilizer is a proper subgroup. -/
namespace Census.Geometry.Recovery.ForcedPhysical
open Machine UniversalCell
variable {X Y : Tiling} {o : Point} {L S : Type*} {G : RootLink.Graph L}

/-- Apply just the two ranks keeping a physical edge fixed. -/
def fan {S : Type*} (s : Fin 4 → S → S) (q : S) (w : List (Fin 2)) : S :=
  w.foldl (fun v r => s r.succ.succ v) q

private theorem fan_cons {A : Type*} (s : Fin 4 → A → A) (q : A) (r : Fin 2) (w : List (Fin 2)) :
    fan s q (r::w)=fan s (s r.succ.succ q) w := rfl

structure Model (G : RootLink.Graph L) (S : Type*) where
  row : L → S
  step : Fin 4 → S → S
  tag : S → Fin 7
  tags : ∀ x, G.tag x=tag (row x)
  steps : ∀ r x, row (G.step r x)=step r.succ (row x)
  zero : ∀ s, step 0 s=s
  separate : ∀ i j, (∀ w : List (Fin 2), tag (fan step i w)=tag (fan step j w)) → i=j

private theorem label_step (m : RootLink.Mark X o G) (r : Fin 3) (x : L) :
    RootLink.label m (G.step r x)=rank X r.succ (RootLink.label m x) := by
  obtain ⟨u,rfl⟩ := m.e.surjective x
  rw [← m.steps,RootLink.label_e,RootLink.label_e,RootLink.siteMove_val,projects]

private theorem observed (m : RootLink.Mark X o G) (D : Model G S) (x : L) (w : List (Fin 2)) :
    typeAt (fan (fun r => rank X r) (RootLink.label m x) w)=D.tag (fan D.step (D.row x) w) := by
  induction w generalizing x with
  | nil => exact (RootLink.typed m x).symm.trans (D.tags x)
  | cons r w ih =>
    simp only [fan_cons]
    rw [←label_step,←D.steps]
    exact ih _

private theorem zero_observation (q : State X) (w : List (Fin 2)) :
    typeAt (fan (fun r => rank X r) (rank X 0 q) w)=typeAt (fan (fun r => rank X r) q w) := by
  induction w generalizing q with
  | nil =>
    induction q using Quotient.inductionOn with
    | _ f => exact zero_type f
  | cons r w ih =>
    simp only [fan_cons]
    rw [←commute X 0 r.succ.succ (by simp) q]
    exact ih _

/-- Every possible physical endpoint label has the same model state. The
two labels need not be the same flag, or even in the same physical orbit. -/
theorem forced_zero (m : RootLink.Mark X o G) (D : Model G S) {x y : L}
    (h : RootLink.label m y=rank X 0 (RootLink.label m x)) : D.row y=D.row x := by
  apply D.separate
  intro w
  rw [←observed m,←observed m,h,zero_observation]

private theorem label_onto (m : RootLink.Mark X o G) (ho : site X.val o) :
    Function.Surjective (RootLink.label m) := by
  intro q
  obtain ⟨u,hu⟩ := root_rep X ho q
  exact ⟨m.e u,(RootLink.label_e m u).trans hu⟩

private theorem lift_step (m : RootLink.Mark X o G) (ho : site X.val o) (D : Model G S)
    (r : Fin 4) (x : L) : ∃ y, RootLink.label m y=rank X r (RootLink.label m x) ∧ D.row y=D.step r (D.row x) := by
  cases r using Fin.cases with
  | zero =>
    obtain ⟨y,hy⟩ := label_onto m ho (rank X 0 (RootLink.label m x))
    exact ⟨y,hy,(forced_zero m D hy).trans (D.zero _).symm⟩
  | succ r => exact ⟨G.step r x,label_step m r x,D.steps r x⟩

/-- Any marked source is congruent to any physical model carrying the specified
named states, rank transitions and observations. No injectivity of the naming
map or equality of the two true stabilizers is assumed. -/
theorem congruence (m : RootLink.Mark X o G) (ho : site X.val o) (D : Model G S)
    (known : S → State Y)
    (tags : ∀ s, typeAt (known s)=D.tag s)
    (steps : ∀ r s, known (D.step r s)=rank Y r (known s))
    (x : L) : Geometry.ambient.r X Y := by
  obtain ⟨h,hh⟩ := Quotient.exists_rep (known (D.row x))
  let f := (m.e.symm x).val
  have observe (u : Flag X.val) (v : Flag Y.val) (j : L) (hu : project u=RootLink.label m j)
      (hv : project v=known (D.row j)) (w : List (Fin 4)) :
      flagType (run (move (X:=X)) u w)=flagType (run (move (X:=Y)) v w) := by
    induction w generalizing u v j with
    | nil =>
      change typeAt (project u)=typeAt (project v)
      rw [hu,hv,tags,←D.tags,RootLink.typed]
    | cons r w ih =>
      obtain ⟨k,hk,he⟩ := lift_step m ho D r j
      apply ih (move r u) (move r v) k
      · rw [←projects,hu,hk]
      · rw [←projects,hv,he,steps]
  obtain ⟨g,gm,_⟩ := (Gallery.rooted_iff f h).mp (observe f h x rfl hh)
  exact ⟨g,gm⟩

#print axioms forced_zero
#print axioms congruence
end Census.Geometry.Recovery.ForcedPhysical
