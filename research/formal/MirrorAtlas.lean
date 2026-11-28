import ChamberDevelopment
import ResidueFan

/-! From a finite mirror system to a labeled chamber quotient. Only finite
single-chamber certificates enter the global development theorem. -/
namespace Census.MirrorDevelopment
open Set Geometry ChamberDevelopment
variable {I : Type*}

structure System (I : Type*) where
  gap : I → Point → ℝ
  mirror : I → Motion
  continuousGap : ∀ i, Continuous (gap i)
  fixes : ∀ i x, gap i x = 0 → (mirror i).toEquiv x = x

namespace System
variable (S : System I)
abbrev body := ResidueFan.chamber S.gap
abbrev perm (i : I) := (S.mirror i).toEquiv
def group := Subgroup.closure (range S.perm)
abbrev G := ↥S.group
abbrev atPoint (p : Point) := ResidueFan.groupAt S.gap S.perm p

theorem included (p : Point) : S.atPoint p ≤ S.group := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,_,rfl⟩
  exact Subgroup.subset_closure ⟨i,rfl⟩

theorem metric (g : S.G) : ∀ x y, coshSq (g.val x) (g.val y) = coshSq x y := by
  obtain ⟨g,hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem g h => obtain ⟨i,rfl⟩ := h; exact (S.mirror i).metric
  | one => exact fun _ _ => rfl
  | mul a b _ _ ha hb => exact fun x y => (ha (b x) (b y)).trans (hb x y)
  | inv a _ ha => intro x y; simpa using (ha (a.symm x) (a.symm y)).symm

def atlas : Atlas S.G where
  body := S.body
  action := S.group.subtype
  metric := S.metric
  residue p := (S.atPoint p.val).comap S.group.subtype
  fixes p _ h := ResidueFan.fixes S.fixes p.val h

def liftAt {p : Point} (h : S.atPoint p) : S.G := ⟨h.val,S.included p h.property⟩

theorem star_eq (p : S.body) : S.atlas.star p = ⋃ h : S.atPoint p.val, h.val '' S.body := by
  ext x
  constructor
  · intro hx
    obtain ⟨h,e⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨h.val.val,h.property⟩,e⟩
  · intro hx
    obtain ⟨h,e⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨S.liftAt h,h.property⟩,e⟩

theorem localData [Finite I] (finite : ∀ p ∈ S.body, (S.atPoint p : Set (Equiv.Perm Point)).Finite)
    (energy : Point → Point → ℝ)
    (improves : ∀ p ∈ S.body, ∀ i, S.gap i p = 0 → ∀ z, S.gap i z < 0 →
      energy p (S.perm i z) < energy p z)
    (folds : ∀ p ∈ S.body, ∀ h ∈ S.atPoint p, ∀ y ∈ S.body, h y ∈ S.body →
      h y = y ∧ h ∈ S.atPoint y) : S.atlas.LocalData where
  downward p := by
    obtain ⟨U,op,hp,small⟩ := ResidueFan.nearbyGroups S.continuousGap S.perm p.property
    exact ⟨Subtype.val ⁻¹' U,op.preimage continuous_subtype_val,hp,fun q hq _ k => small q.val hq k⟩
  finite p := by
    change (Subtype.val ⁻¹' (S.atPoint p.val : Set (Equiv.Perm Point)) : Set S.G).Finite
    exact (finite p.val p.property).preimage Subtype.val_injective.injOn
  fills p := by
    rw [S.star_eq]
    exact ResidueFan.covers S.continuousGap S.fixes p.property (finite _ p.property)
      (fun h hh => (S.atlas.motion ⟨h,S.included _ hh⟩).continuous) (energy p.val) (improves _ p.property)
  folds p := by
    refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
    intro y _ z _ h mem eq
    have hz : h.val y.val ∈ S.body := eq ▸ z.property
    obtain ⟨e,k⟩ := folds _ p.property h.val mem _ y.property hz
    exact ⟨Subtype.ext (e.symm.trans eq),k⟩

theorem joins (faces : ∀ i, ∃ y ∈ S.body, S.gap i y = 0) : S.atlas.ConnectedLabels := by
  let A := S.atlas
  let R := Relation.ReflTransGen A.Joins
  have left (g : S.G) {a b : S.G} (r : R a b) : R (g*a) (g*b) := by
    induction r with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨y,hy⟩ := e
      exact ih.tail ⟨y,by simpa [mul_assoc] using hy⟩
  have reverse : Symmetric A.Joins := by
    rintro a b ⟨y,h⟩
    exact ⟨y,by simpa using (A.residue y).inv_mem h⟩
  let H : Subgroup S.G := {
    carrier := {g | R 1 g}
    one_mem' := .refl
    mul_mem' := by intro g h e f; exact e.trans (by simpa using left g f)
    inv_mem' := by intro g e; simpa using left g⁻¹ (Relation.ReflTransGen.symmetric reverse e) }
  have subgroup : S.group ≤ H.map S.group.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨y,hy,wall⟩ := faces i
    let m : S.G := ⟨S.perm i,Subgroup.subset_closure ⟨i,rfl⟩⟩
    refine ⟨m,?_,rfl⟩
    change R 1 m
    apply Relation.ReflTransGen.single
    refine ⟨⟨y,hy⟩,?_⟩
    simpa [A,atlas,m] using ResidueFan.mirror_mem S.perm wall
  intro g
  obtain ⟨h,hh,eq⟩ := subgroup g.property
  have e : h=g := Subtype.ext eq
  exact e ▸ hh

#print axioms localData
#print axioms joins
end System
end Census.MirrorDevelopment
