import GeometricGlobalGraph

/-! The full typed automorphism group of a site link and the subgroup induced by
actual ambient symmetries. The marking uses only the three ranks fixing the
site and the seven intrinsic metric types. -/
namespace Census.Geometry.Recovery.RootLink
open Machine
variable {X : Tiling} {o : Point} {L : Type*}

structure Graph (L : Type*) where
  step : Fin 3 → L → L
  tag : L → Fin 7

structure Mark (X : Tiling) (o : Point) {L : Type*} (G : Graph L) where
  e : AtSite X.val o ≃ L
  steps : ∀ r u, e (siteMove r u)=G.step r (e u)
  tags : ∀ u, G.tag (e u)=flagType u.val

def Aut (G : Graph L) : Subgroup (Equiv.Perm L) where
  carrier := {s | (∀ r u, s (G.step r u)=G.step r (s u)) ∧ ∀ u, G.tag (s u)=G.tag u}
  one_mem' := ⟨fun _ _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨as',at'⟩ ⟨bs,bt⟩
    exact ⟨fun r u => (congrArg a (bs r u)).trans (as' r (b u)),fun u => (at' (b u)).trans (bt u)⟩
  inv_mem' := by
    rintro a ⟨s,t⟩
    constructor
    · intro r u
      apply a.injective
      simpa using (s r (a.symm u)).symm
    · intro u
      simpa using (t (a.symm u)).symm

private theorem ext_flag {A : Family} {f h : Flag A} (k : f.kind=h.kind)
    (c : f.cell=h.cell) (x : f.x=h.x) (n : ∀ i, f.neighbor i=h.neighbor i) : f=h := by
  have := funext n
  cases f; cases h; congr

private def inverse (g : Stabilizer X.val o) : Stabilizer X.val o :=
  ⟨g.val.inv,maps_inv g.property.1,g.val.toEquiv.symm_apply_eq.mpr g.property.2.symm⟩

def action (g : Stabilizer X.val o) : Equiv.Perm (AtSite X.val o) where
  toFun u := moved u g
  invFun u := moved u (inverse g)
  left_inv u := by
    apply Subtype.ext
    refine ext_flag rfl ?_ (g.val.toEquiv.symm_apply_apply _) (fun _ => g.val.toEquiv.symm_apply_apply _)
    change g.val.toEquiv.symm '' (g.val.toEquiv '' u.val.cell)=_
    simp
  right_inv u := by
    apply Subtype.ext
    refine ext_flag rfl ?_ (g.val.toEquiv.apply_symm_apply _) (fun _ => g.val.toEquiv.apply_symm_apply _)
    change g.val.toEquiv '' (g.val.toEquiv.symm '' u.val.cell)=_
    simp

theorem siteMove_val (r : Fin 3) (u : AtSite X.val o) :
    (siteMove r u).val=move (X:=X) r.succ u.val := by fin_cases r <;> rfl

private theorem step_twice (r : Fin 3) (u : AtSite X.val o) : siteMove r (siteMove r u)=u := by
  apply Subtype.ext
  rw [siteMove_val,siteMove_val,move_involutive r.succ]

private theorem action_step (g : Stabilizer X.val o) (r : Fin 3) (u : AtSite X.val o) :
    action g (siteMove r u)=siteMove r (action g u) := by
  apply Subtype.ext
  fin_cases r
  · rfl
  · rfl
  · exact (FacetRank.equivariant g.val g.property.1 u.val).symm

variable {G : Graph L}
def induced (m : Mark X o G) (g : Stabilizer X.val o) : Equiv.Perm L :=
  m.e.symm.trans ((action g).trans m.e)

theorem induced_apply (m : Mark X o G) (g : Stabilizer X.val o) (u : AtSite X.val o) :
    induced m g (m.e u)=m.e (moved u g) := by simp [induced,action]

theorem induced_mem (m : Mark X o G) (g : Stabilizer X.val o) : induced m g ∈ Aut G := by
  constructor
  · intro r x
    obtain ⟨u,rfl⟩ := m.e.surjective x
    rw [←m.steps,induced_apply,induced_apply,←m.steps]
    exact congrArg m.e (action_step g r u)
  · intro x
    obtain ⟨u,rfl⟩ := m.e.surjective x
    rw [induced_apply,m.tags,m.tags]
    exact (type_invariant (matched u g).2.2.2).symm

/-- Commutation with ranks on the connected site determines a permutation
from the image of any single flag, even if the automorphism reverses orientation. -/
theorem eval_rigid (m : Mark X o G) (x : L) {a b : Equiv.Perm L} (ha : a∈Aut G)
    (hb : b∈Aut G) (hit : a x=b x) : a=b := by
  obtain ⟨v,rfl⟩ := m.e.surjective x
  let P (u : AtSite X.val o) := a (m.e u)=b (m.e u)
  have forward (r) (u) (h : P u) : P (siteMove r u) := by
    change a (m.e (siteMove r u))=b (m.e (siteMove r u))
    rw [m.steps,ha.1,hb.1,h]
  have iffstep (u w : AtSite X.val o) (h : ∃ r, siteMove r u=w) : P u ↔ P w := by
    obtain ⟨r,rfl⟩ := h
    exact ⟨forward r u,fun t => (step_twice r u) ▸ forward r _ t⟩
  have along {u w : AtSite X.val o} (p : SitePath u w) : P u ↔ P w := by
    induction p with
    | rel _ _ h => exact iffstep _ _ h
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  apply Equiv.ext
  intro y
  obtain ⟨w,rfl⟩ := m.e.surjective y
  exact (along (physical_flags_at_site_connected v w)).mp hit

def label (m : Mark X o G) (x : L) : State X := project (m.e.symm x).val
@[simp] theorem label_e (m : Mark X o G) (u : AtSite X.val o) : label m (m.e u)=project u.val := by
  simp [label]

/-- This subgroup is determined by the actual tiling's state labels.
Its membership admits the single-flag test below. -/
def ambient (m : Mark X o G) : Subgroup (Equiv.Perm L) where
  carrier := {a | a∈Aut G ∧ ∀ x, label m (a x)=label m x}
  one_mem' := ⟨(Aut G).one_mem,fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨aG,aL⟩ ⟨bG,bL⟩
    exact ⟨(Aut G).mul_mem aG bG,fun x => (aL (b x)).trans (bL x)⟩
  inv_mem' := by
    rintro a ⟨aG,aL⟩
    exact ⟨(Aut G).inv_mem aG,fun x => by simpa using (aL (a.symm x)).symm⟩

theorem ambient_le (m : Mark X o G) : ambient m ≤ Aut G := fun _ h => h.1

theorem induced_ambient (m : Mark X o G) (g : Stabilizer X.val o) : induced m g ∈ ambient m := by
  refine ⟨induced_mem m g,?_⟩
  intro x
  obtain ⟨u,rfl⟩ := m.e.surjective x
  rw [induced_apply,label_e,label_e]
  exact Eq.symm (Quotient.sound (show (flagOrbits X.val).r u.val (moved u g).val from
    ⟨g.val,g.property.1,matched u g⟩))

theorem label_eq_iff_motion (m : Mark X o G) (x y : L) :
    label m x=label m y ↔ ∃ g : Stabilizer X.val o, induced m g x=y := by
  obtain ⟨u,rfl⟩ := m.e.surjective x
  obtain ⟨v,rfl⟩ := m.e.surjective y
  rw [label_e,label_e]
  constructor
  · intro h
    obtain ⟨g,gm,f⟩ := @Quotient.exact _ (flagOrbits X.val) u.val v.val h
    let a : Stabilizer X.val o := ⟨g,gm,rootWitnessFixes f⟩
    exact ⟨a,(induced_apply m a u).trans (congrArg m.e (Subtype.ext
      (ext_flag f.1 f.2.1 f.2.2.1 f.2.2.2)))⟩
  · rintro ⟨g,h⟩
    have t := ((induced_ambient m g).2 (m.e u)).symm
    rwa [h,label_e,label_e] at t

theorem ambient_single_flag (m : Mark X o G) (x : L) {a : Equiv.Perm L} (h : a∈Aut G) :
    a∈ambient m ↔ label m (a x)=label m x := by
  refine ⟨fun p => p.2 x,?_⟩
  intro p
  obtain ⟨g,eq⟩ := (label_eq_iff_motion m x (a x)).mp p.symm
  exact eval_rigid m x (induced_mem m g) h eq ▸ induced_ambient m g

/-- Every element of the subgroup comes from a unique ambient motion fixing
the site. It suffices to compare images of one ordered flag. -/
theorem ambient_iff_motion (m : Mark X o G) (x : L) (a : Equiv.Perm L) :
    a∈ambient m ↔ ∃! g : Stabilizer X.val o, induced m g=a := by
  constructor
  · intro h
    obtain ⟨g,eq⟩ := (label_eq_iff_motion m x (a x)).mp (h.2 x).symm
    refine ⟨g,eval_rigid m x (induced_mem m g) h.1 eq,?_⟩
    intro k hk
    obtain ⟨u,rfl⟩ := m.e.surjective x
    have same := (congrArg (fun s : Equiv.Perm L => s (m.e u)) hk).trans eq.symm
    rw [induced_apply,induced_apply] at same
    have y := congrArg Subtype.val (m.e.injective same)
    exact Subtype.ext (motion_unique (matched u k) (y ▸ matched u g))
  · rintro ⟨g,rfl,_⟩
    exact induced_ambient m g

#print axioms eval_rigid
#print axioms ambient_iff_motion
end Census.Geometry.Recovery.RootLink
