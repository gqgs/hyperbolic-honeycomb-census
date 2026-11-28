import ChamberQuotient
namespace Census.ChamberDevelopment.Atlas
open Set Topology Geometry
variable {G : Type*} [Group G] (A : Atlas G)

def star (p : A.body) := ⋃ h : A.residue p, A.action h.val '' A.body

/-- All conditions concern a single chamber and its incident subgroups. -/
structure LocalData : Prop where
  downward : A.Downward
  finite : ∀ p, (A.residue p : Set G).Finite
  fills : ∀ p, p.val ∈ interior (A.star p)
  folds : ∀ p, ∃ U : Set A.body, IsOpen U ∧ p ∈ U ∧
    ∀ y ∈ U, ∀ z ∈ U, ∀ h ∈ A.residue p, A.action h y.val=z.val → y=z ∧ h ∈ A.residue y

theorem openDevelop (cp : IsCompact A.body) (data : A.LocalData) : IsOpenMap A.develop := by
  classical
  letI : CompactSpace A.body := isCompact_iff_compactSpace.mp cp
  intro U ou
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  induction z using Quotient.inductionOn with | _ a =>
    rcases a with ⟨g,p⟩
    change A.includeAt g p ∈ U at hz
    letI := (data.finite p).fintype
    let bad (h : A.residue p) := (fun y : A.body => A.action (g*h.val) y.val) ''
      (A.includeAt (g*h.val) ⁻¹' U)ᶜ
    have closedBad (h : A.residue p) : IsClosed (bad h) :=
      (((ou.preimage (A.continuousInclude _)).isClosed_compl.isCompact).image
        ((A.motion _).continuous.comp continuous_subtype_val)).isClosed
    let O := (A.action g '' interior (A.star p)) \ (⋃ h, bad h)
    have openO : IsOpen O := ((A.homeo g).isOpenMap _ isOpen_interior).sdiff (isClosed_iUnion_of_finite closedBad)
    have mem : A.develop (A.includeAt g p) ∈ O := by
      refine ⟨⟨p.val,data.fills p,rfl⟩,?_⟩
      intro h
      obtain ⟨k,y,hy,ey⟩ := mem_iUnion.mp h
      change A.action (g*k.val) y.val = A.action g p.val at ey
      rw [map_mul,Equiv.Perm.mul_apply] at ey
      have ye := (A.action g).injective ey
      have yp : y=p := Subtype.ext ((A.action k.val).injective (ye.trans (A.fixes p _ k.property).symm))
      subst y
      have same : A.includeAt g p = A.includeAt (g*k.val) p := A.same.mpr ⟨rfl,by simp⟩
      apply hy
      change A.includeAt (g*k.val) p ∈ U
      rwa [← same]
    refine Filter.mem_of_superset (openO.mem_nhds mem) ?_
    rintro x ⟨⟨a,ha,rfl⟩,notbad⟩
    obtain ⟨k,y,hy,rfl⟩ := mem_iUnion.mp (interior_subset ha : a ∈ A.star p)
    let b : A.body := ⟨y,hy⟩
    have eq : A.action (g*k.val) b.val = A.action g (A.action k.val y) := by rw [map_mul]; rfl
    refine ⟨A.includeAt (g*k.val) b,?_,eq⟩
    by_contra outside
    exact notbad (mem_iUnion.mpr ⟨k,b,outside,eq⟩)

theorem localDevelop (cp : IsCompact A.body) (data : A.LocalData) : IsLocalHomeomorph A.develop := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro z
  induction z using Quotient.inductionOn with | _ a =>
    rcases a with ⟨g,p⟩
    obtain ⟨U,ou,up,down⟩ := data.downward p
    obtain ⟨V,ov,vp,folding⟩ := data.folds p
    let B := A.tube g (A.residue p) (U ∩ V)
    have small (q) (h : q ∈ U ∩ V) := down q h.1
    have op : IsOpen B := A.openTube (ou.inter ov) small
    refine ⟨B,op.mem_nhds ((A.inTube small p).mpr ⟨⟨up,vp⟩,by simp⟩),?_⟩
    apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (A.continuousDevelop.comp continuous_subtype_val) _ ((A.openDevelop cp data).restrict op)
    rintro ⟨_,⟨h,hh,y,hy,rfl⟩⟩ ⟨_,⟨k,hk,t,ht,rfl⟩⟩ eq
    change A.action (g*h) y.val = A.action (g*k) t.val at eq
    simp only [map_mul,Equiv.Perm.mul_apply] at eq
    have e := (A.action g).injective eq
    have act : A.action (k⁻¹*h) y.val=t.val := by simp [e]
    obtain ⟨rfl,par⟩ := folding _ hy.2 _ ht.2 _ ((A.residue p).mul_mem ((A.residue p).inv_mem hk) hh) act
    exact Subtype.ext (A.same.mpr ⟨rfl,by simpa [mul_assoc] using par⟩).symm

def Joins (g h : G) := ∃ p : A.body, g⁻¹*h ∈ A.residue p
def ConnectedLabels := ∀ g, Relation.ReflTransGen A.Joins 1 g

theorem preconnected (p : A.body) [PreconnectedSpace A.body] (joins : A.ConnectedLabels) : PreconnectedSpace A.Space := by
  let o := A.includeAt 1 p
  have conn (g : G) : IsPreconnected (range (A.includeAt g)) :=
    isPreconnected_range (A.continuousInclude g)
  have near (g : G) : range (A.includeAt g) ⊆ connectedComponent o := by
    induction joins g with
    | refl => exact (conn 1).subset_connectedComponent ⟨p,rfl⟩
    | @tail b c _ edge ih =>
      obtain ⟨q,hq⟩ := edge
      have eq : A.includeAt b q = A.includeAt c q := A.same.mpr ⟨rfl,hq⟩
      have crossed : A.includeAt c q ∈ connectedComponent o := eq ▸ ih ⟨q,rfl⟩
      rw [connectedComponent_eq crossed]
      exact (conn c).subset_connectedComponent ⟨q,rfl⟩
  have all : connectedComponent o = univ := eq_univ_of_forall (fun x => by
    induction x using Quotient.inductionOn with | _ a => exact near a.1 ⟨a.2,rfl⟩)
  exact ⟨all ▸ isPreconnected_connectedComponent⟩

theorem compactRepresentatives (cp : IsCompact A.body) :
    ∃ K : Set A.Space, IsCompact K ∧ Translates A.develop K := by
  letI : CompactSpace A.body := isCompact_iff_compactSpace.mp cp
  refine ⟨range (A.includeAt 1),isCompact_range (A.continuousInclude _),?_⟩
  intro z
  induction z using Quotient.inductionOn with | _ a =>
    rcases a with ⟨g,p⟩
    exact ⟨A.includeAt 1 p,⟨p,rfl⟩,A.reindex g,A.motion g,congrArg (fun k => A.includeAt k p) (mul_one g),A.equivariant g⟩

noncomputable def global (p : A.body) [PreconnectedSpace A.body] (cp : IsCompact A.body)
    (data : A.LocalData) (joins : A.ConnectedLabels) : A.Space ≃ₜ Point := by
  letI := A.hausdorff data.downward
  letI := A.preconnected p joins
  let witness := A.compactRepresentatives cp
  exact globalKlein A.develop (A.includeAt 1 p) (A.localDevelop cp data)
    witness.choose witness.choose_spec.1 witness.choose_spec.2

@[simp] theorem global_apply (p : A.body) [PreconnectedSpace A.body] (cp : IsCompact A.body)
    (data : A.LocalData) (joins : A.ConnectedLabels) (x : A.Space) :
    A.global p cp data joins x = A.develop x := rfl

theorem fundamental (p : A.body) [PreconnectedSpace A.body] (cp : IsCompact A.body)
    (data : A.LocalData) (joins : A.ConnectedLabels) {g h : G} {y z : A.body} :
    A.action g y.val = A.action h z.val ↔ y=z ∧ g⁻¹*h ∈ A.residue y := by
  constructor
  · intro eq
    apply A.same.mp
    apply (A.global p cp data joins).injective
    simpa only [global_apply,develop_include] using eq
  · exact fun r => congrArg A.develop (A.same.mpr r)

theorem chamberCover (p : A.body) [PreconnectedSpace A.body] (cp : IsCompact A.body)
    (data : A.LocalData) (joins : A.ConnectedLabels) (x : Point) : ∃ g : G, ∃ y : A.body, A.action g y.val=x := by
  obtain ⟨z,eq⟩ := (A.global p cp data joins).surjective x
  induction z using Quotient.inductionOn with | _ a => exact ⟨a.1,a.2,eq⟩

/-- Discreteness is derived after development. A neighborhood meets only
labels in one coset of the finite residue. -/
theorem locallyFinite (p : A.body) [PreconnectedSpace A.body] (cp : IsCompact A.body)
    (data : A.LocalData) (joins : A.ConnectedLabels) : LocallyFinite (fun g : G => A.action g '' A.body) := by
  let e := A.global p cp data joins
  intro x
  obtain ⟨g,y,rfl⟩ := A.chamberCover p cp data joins x
  obtain ⟨U,ou,uy,down⟩ := data.downward y
  let B := A.tube g (A.residue y) U
  have op : IsOpen B := A.openTube ou down
  refine ⟨e '' B,(e.isOpenMap B op).mem_nhds ⟨A.includeAt g y,(A.inTube down y).mpr ⟨uy,by simp⟩,rfl⟩,?_⟩
  apply ((data.finite y).image (fun h => g*h)).subset
  rintro h ⟨_,⟨a,ha,rfl⟩,b,hb,eq⟩
  let z : A.body := ⟨a,ha⟩
  have ez : b=A.includeAt h z := e.injective eq
  have bh := ((A.inTube down z).mp (ez ▸ hb)).2
  exact ⟨g⁻¹*h,bh,by simp⟩

#print axioms global
#print axioms fundamental
#print axioms locallyFinite
end Census.ChamberDevelopment.Atlas
