import RootOrbits
import SolidDiameters
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! Recover the actual ordered flags at a site from a tiling. The incident
solids and their metric neighbors determine every flag, before choosing a
coordinate marking or quotient by the symmetry stabilizer. -/
namespace Census.Geometry.Recovery
open Set
abbrev Neighbors (k : Kind) (A : Cell) (x : Point) :=
  {y : Point // corner k A y ∧ coshSq x y=64}
abbrev Incident (X : Family) (o : Point) (k : Kind) :=
  {A : Cell // A∈X ∧ corner k A o}
abbrev AtSite (X : Family) (o : Point) := {f : Flag X // f.x=o}

theorem coord_inj (k : Kind) : Function.Injective (coord k) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  have get (f : V → ℝ) := congrArg f eq
  have n := (denomPositive k).ne'
  have A := (div_left_inj' n).mp (get V.x)
  have B := (div_left_inj' n).mp (get V.y)
  have C := (div_left_inj' n).mp (get V.z)
  exact Prod.ext (by exact_mod_cast A) (Prod.ext (by exact_mod_cast B) (by exact_mod_cast C))

theorem sites_nodup (k : Kind) : (sites k).Nodup := by cases k <;> decide +kernel

private noncomputable def metricNeighbors {k : Kind} {A : Cell} {g : Motion}
    (h : modelCopy A k g) (a : Z3) (ha : a ∈ sites k) :
    {b // b ∈ (sites k).filter (edge k a)} ≃ Neighbors k A (g.toEquiv (placedSite k a ha)) := by
  let f (b : {b // b ∈ (sites k).filter (edge k a)}) : Neighbors k A (g.toEquiv (placedSite k a ha)) :=
    let hb := List.mem_filter.mp b.property
    let y := placedSite k b.val hb.1
    ⟨g.toEquiv y,⟨g,h,y,⟨b.val,hb.1,rfl⟩,rfl⟩,(g.metric _ _).trans ((edge_iff_distance k ha hb.1).mp hb.2)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j e
    have p := g.toEquiv.injective (congrArg Subtype.val e)
    exact Subtype.ext (coord_inj k (congrArg Subtype.val p))
  · rintro ⟨z,hz,dz⟩
    obtain ⟨_,y,⟨b,hb,hy⟩,rfl⟩ := (intrinsicCorners h k z).mp hz
    have ey : y=placedSite k b hb := Subtype.ext hy
    subst y
    have dist := (g.metric _ _).symm.trans dz
    exact ⟨⟨b,List.mem_filter.mpr ⟨hb,(edge_iff_distance k ha hb).mpr dist⟩⟩,rfl⟩

theorem three {k A x} (hx : corner k A x) : Nonempty (Fin 3 ≃ Neighbors k A x) := by
  obtain ⟨g,copy,p,⟨a,ha,hp⟩,rfl⟩ := hx
  have eq : p=placedSite k a ha := Subtype.ext hp
  subst p
  exact ⟨((finCongr (everySiteHasThreeEdges k ha)).symm.trans
    (List.Nodup.getEquiv _ ((sites_nodup k).filter _))).trans (metricNeighbors copy a ha)⟩

private noncomputable def ordering {k A x} (hx : corner k A x)
    (f : Fin 3 → Neighbors k A x) (inj : Function.Injective f) : Fin 3 ≃ Neighbors k A x := by
  let e := (three hx).some
  refine Equiv.ofBijective f ⟨inj,?_⟩
  have sur := (Finite.injective_iff_surjective).mp (e.symm.injective.comp inj)
  intro y
  obtain ⟨i,hi⟩ := sur (e.symm y)
  exact ⟨i,e.symm.injective hi⟩

abbrev Description (X : Family) (o : Point) :=
  (k : Kind) × (c : Incident X o k) × (Fin 3 ≃ Neighbors k c.val o)

noncomputable def describe {X : Family} {o : Point} : AtSite X o ≃ Description X o where
  toFun := by
    rintro ⟨f,hf⟩
    subst o
    let c : Incident X f.x f.kind := ⟨f.cell,f.memberX,by
        obtain ⟨g,h,x,_⟩ := f.cornerFrame; exact ⟨g,h,x⟩⟩
    exact ⟨f.kind,c,ordering c.property.2 (fun i => ⟨f.neighbor i,by
        obtain ⟨g,h,_,n⟩ := f.cornerFrame; exact ⟨⟨g,h,n i⟩,f.edges i⟩⟩)
        (fun _ _ eq => f.separate (congrArg Subtype.val eq))⟩
  invFun
    | ⟨k,c,n⟩ => ⟨{
        kind := k
        cell := c.val
        x := o
        neighbor i := (n i).val
        memberX := c.property.1
        separate := fun _ _ h => n.injective (Subtype.ext h)
        cornerFrame := by
          obtain ⟨g,h,x⟩ := c.property.2
          exact ⟨g,h,x,fun i => ((intrinsicCorners h k _).mp (n i).property.1).2⟩
        edges i := (n i).property.2
      },rfl⟩
  left_inv := by
    rintro ⟨f,hf⟩
    subst o
    cases f
    rfl
  right_inv
    | ⟨k,c,n⟩ => by
      apply congrArg (fun e : Fin 3 ≃ Neighbors k c.val o => (⟨k,c,e⟩ : Description X o))
      apply Equiv.ext
      intro i
      rfl

abbrev FiniteFlags := (Fin 8 × Equiv.Perm (Fin 3)) ⊕
  ((Fin 24 × Equiv.Perm (Fin 3)) ⊕ (Fin 24 × Equiv.Perm (Fin 3)))

private def split : ((k : Kind) × (Fin (inventory k) × Equiv.Perm (Fin 3))) ≃ FiniteFlags where
  toFun
    | ⟨.tetra,v⟩ => .inl v
    | ⟨.truncatedTetra,v⟩ => .inr (.inl v)
    | ⟨.truncatedOcta,v⟩ => .inr (.inr v)
  invFun
    | .inl v => ⟨.tetra,v⟩
    | .inr (.inl v) => ⟨.truncatedTetra,v⟩
    | .inr (.inr v) => ⟨.truncatedOcta,v⟩
  left_inv := by rintro ⟨k,v⟩; cases k <;> rfl
  right_inv := by rintro (v|v|v) <;> rfl

/-- The finite coordinate choices are used only to count the intrinsic
flags. No specific order is imposed on actual neighbors or incident cells. -/
noncomputable def flagNumbering (X : Tiling) (o : Point) (ho : site X.val o) :
    AtSite X.val o ≃ Fin 336 := by
  let atCell (k : Kind) (c : Incident X.val o k) :
      (Fin 3 ≃ Neighbors k c.val o) ≃ Equiv.Perm (Fin 3) :=
    Equiv.equivCongr (Equiv.refl _) (three c.property.2).some.symm
  let e (k : Kind) := (Equiv.sigmaCongrRight (atCell k)).trans
    ((Equiv.sigmaEquivProd (Incident X.val o k) _).trans
      (Equiv.prodCongr (X.property.incidence o ho k).some (Equiv.refl _)))
  apply (describe.trans ((Equiv.sigmaCongrRight e).trans split)).trans
  apply Fintype.equivFinOfCardEq
  simp [FiniteFlags,Fintype.card_perm,Nat.factorial]

theorem card_root_flags (X : Tiling) {o : Point} (ho : site X.val o) :
    Nat.card (AtSite X.val o) = 336 := Nat.card_eq_of_equiv_fin (flagNumbering X o ho)

#print axioms flagNumbering
#print axioms card_root_flags
end Census.Geometry.Recovery
