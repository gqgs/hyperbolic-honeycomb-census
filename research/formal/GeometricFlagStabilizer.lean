import GeometricFlagRigidity
import GeometricFlagRanks

/-! Free action of the entire ambient stabilizer on the 336 intrinsic
ordered root flags. The quotient is the actual global flag-orbit set by
vertex transitivity. -/
namespace Census.Geometry.Recovery

abbrev Stabilizer (X : Family) (o : Point) := {g : Motion // maps g X X ∧ g.toEquiv o=o}
abbrev rootRelation (X : Family) (o : Point) := atRoot (flagOrbits X) Flag.x o

private theorem flag_ext {X : Family} {f h : Flag X}
    (k : f.kind=h.kind) (c : f.cell=h.cell) (x : f.x=h.x) (n : f.neighbor=h.neighbor) : f=h := by
  cases f; cases h; congr

def moved {X : Family} {o : Point} (f : AtSite X o) (g : Stabilizer X o) : AtSite X o :=
  ⟨f.val.transport g.val g.property.1,(congrArg g.val.toEquiv f.property).trans g.property.2⟩
theorem matched {X : Family} {o : Point} (f : AtSite X o) (g : Stabilizer X o) :
    Matches g.val f.val (moved f g).val := ⟨rfl,rfl,rfl,fun _ => rfl⟩

noncomputable def orbitFiber {X : Family} {o : Point} (q : Quotient (rootRelation X o)) :
    Stabilizer X o ≃ {u : AtSite X o // Quotient.mk (rootRelation X o) u=q} := by
  let f := q.out
  have hq : Quotient.mk (rootRelation X o) f=q := Quotient.out_eq q
  let move (g : Stabilizer X o) : {u : AtSite X o // Quotient.mk (rootRelation X o) u=q} :=
    ⟨moved f g,(Eq.symm (Quotient.sound (show (rootRelation X o).r f (moved f g) from
      ⟨g.val,g.property.1,matched f g⟩))).trans hq⟩
  apply Equiv.ofBijective move
  constructor
  · intro g h eq
    have tgt : (moved f g).val=(moved f h).val := congrArg (fun u => u.val.val) eq
    exact Subtype.ext (motion_unique (matched f g) (tgt ▸ matched f h))
  · rintro ⟨u,eq⟩
    have rel : (rootRelation X o).r f u := Quotient.exact (hq.trans eq.symm)
    obtain ⟨g,hg,hit⟩ := rel
    let s : Stabilizer X o := ⟨g,hg,rootWitnessFixes hit⟩
    exact ⟨s,Subtype.ext (Subtype.ext (flag_ext hit.1 hit.2.1 hit.2.2.1 (funext hit.2.2.2)))⟩

/-- Decompose actual flags at the chosen site into global orbit and the
unique root symmetry taking the chosen representative to that flag. -/
noncomputable def stateTimesStabilizer (X : Tiling) (o : Point) (ho : site X.val o) :
    AtSite X.val o ≃ Quotient (flagOrbits X.val) × Stabilizer X.val o :=
  (Equiv.sigmaFiberEquiv (Quotient.mk (rootRelation X.val o))).symm.trans
    ((Equiv.sigmaCongrRight (fun q => (orbitFiber q).symm)).trans
      ((Equiv.sigmaEquivProd _ _).trans
        (Equiv.prodCongr (geometricRootOrbitEquiv X o ho) (Equiv.refl _))))

theorem state_count (X : Tiling) (o : Point) (ho : site X.val o) :
    Nat.card (Quotient (flagOrbits X.val)) * Nat.card (Stabilizer X.val o) = 336 := by
  rw [← Nat.card_prod,← Nat.card_congr (stateTimesStabilizer X o ho),card_root_flags X ho]

theorem stabilizer_finite (X : Tiling) (o : Point) (ho : site X.val o) : Finite (Stabilizer X.val o) := by
  have h := state_count X o ho
  have pos : 0 < Nat.card (Stabilizer X.val o) := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h
    contradiction
  exact (Nat.card_pos_iff.mp pos).2

#print axioms stateTimesStabilizer
#print axioms state_count
end Census.Geometry.Recovery
