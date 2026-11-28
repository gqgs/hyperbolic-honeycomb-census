import GeometricFlagRecovery

/-! The two rank changes internal to a pointed cell permute its three
metric edge neighbors. They commute with every ambient congruence and hence
act on actual flag orbits. -/
namespace Census.Geometry.Recovery

def reorder {X : Family} (e : Equiv.Perm (Fin 3)) (f : Flag X) : Flag X where
  kind := f.kind
  cell := f.cell
  x := f.x
  neighbor i := f.neighbor (e i)
  memberX := f.memberX
  separate := f.separate.comp e.injective
  cornerFrame := by
    obtain ⟨g,h,x,n⟩ := f.cornerFrame
    exact ⟨g,h,x,fun i => n (e i)⟩
  edges i := f.edges (e i)

theorem reorder_comp {X : Family} (s t : Equiv.Perm (Fin 3)) (f : Flag X) :
    reorder s (reorder t f) = reorder (s.trans t) f := rfl

def mapsFlag {X Y : Family} (g : Motion) (m : maps g X Y) (f : Flag X) : Flag Y where
  kind := f.kind
  cell := g.toEquiv '' f.cell
  x := g.toEquiv f.x
  neighbor i := g.toEquiv (f.neighbor i)
  memberX := (m _).mp f.memberX
  separate := g.toEquiv.injective.comp f.separate
  edges i := (g.metric _ _).trans (f.edges i)
  cornerFrame := by
    obtain ⟨s,hs,hx,hn⟩ := f.cornerFrame
    refine ⟨s.then g,?_,?_,?_⟩
    · change g.toEquiv '' f.cell = _
      rw [hs]; simp [Motion.then,Set.image_image]
    · obtain ⟨y,hy,he⟩ := hx
      exact ⟨y,hy,congrArg g.toEquiv he⟩
    · intro i
      obtain ⟨y,hy,he⟩ := hn i
      exact ⟨y,hy,congrArg g.toEquiv he⟩

theorem mapped_reorder {X Y : Family} (g : Motion) (m : maps g X Y) (e : Equiv.Perm (Fin 3))
    (f : Flag X) : mapsFlag g m (reorder e f) = reorder e (mapsFlag g m f) := rfl

theorem meets_same_ranks {X : Family} (e : Equiv.Perm (Fin 3)) {f h : Flag X}
    (eq : (flagOrbits X).r f h) : (flagOrbits X).r (reorder e f) (reorder e h) := by
  obtain ⟨g,hm,k,c,o,n⟩ := eq
  exact ⟨g,hm,k,c,o,fun i => n (e i)⟩

def orbitRank {X : Family} (e : Equiv.Perm (Fin 3)) : Equiv.Perm (Quotient (flagOrbits X)) where
  toFun := Quotient.map (reorder e) (fun _ _ h => meets_same_ranks e h)
  invFun := Quotient.map (reorder e.symm) (fun _ _ h => meets_same_ranks e.symm h)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ f =>
      apply congrArg (Quotient.mk _)
      cases f
      simp [reorder]
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ f =>
      apply congrArg (Quotient.mk _)
      cases f
      simp [reorder]

theorem orbitRank_sq {X : Family} (i j : Fin 3) (s : Quotient (flagOrbits X)) :
    orbitRank (Equiv.swap i j) (orbitRank (Equiv.swap i j) s) = s := by
  induction s using Quotient.inductionOn with
  | _ f =>
    apply congrArg (Quotient.mk _)
    cases f
    simp [reorder]

/-- Every global orbit has an actual root flag representative. A
single inventory bound therefore bounds the unmarked state count. -/
theorem card_flag_orbits_le (X : Tiling) {o : Point} (ho : site X.val o) :
    Nat.card (Quotient (flagOrbits X.val)) ≤ 336 := by
  let e := geometricRootOrbitEquiv X o ho
  letI : Finite (AtSite X.val o) := Finite.of_equiv _ (flagNumbering X o ho).symm
  rw [← Nat.card_congr e,← card_root_flags X ho]
  exact Nat.card_le_card_of_surjective _ (Quotient.mk_surjective)

#print axioms orbitRank_sq
#print axioms card_flag_orbits_le
end Census.Geometry.Recovery
