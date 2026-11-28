import PanelQuotient
namespace Census.PanelDevelopment.Panels
open Set Geometry Topology
variable {I : Type*} (P : Panels I)

def star (i : I) (x : Point) := ⋃ j : P.labels i x, P.body j.val

/-- Conditions on the finite abstract star of an individual lifted point.
Only labels sharing that particular quotient point enter the comparison. -/
structure LocalStars : Prop where
  fills : ∀ i x, x ∈ P.body i → x ∈ interior (P.star i x)
  agrees : ∀ i x, x ∈ P.body i → ∃ U, IsOpen U ∧ x ∈ U ∧
    ∀ j ∈ P.labels i x, ∀ k ∈ P.labels i x, ∀ y ∈ U, y ∈ P.body j → y ∈ P.body k → y ∈ P.contact j k

theorem openDevelop (stars : P.LocalStars) : IsOpenMap P.develop := by
  classical
  intro U op
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hu,rfl⟩
  induction z using Quotient.inductionOn with | _ a =>
    obtain ⟨i,x⟩ := a
    change P.inc i x ∈ U at hu
    let J := ↥(P.labels i x.val)
    letI : Fintype J := (P.finiteLabels i x.val).fintype
    let bad (j : J) := Subtype.val '' (P.inc j.val ⁻¹' U)ᶜ
    have closed (j : J) : IsClosed (bad j) := by
      letI : CompactSpace (P.body j.val) := isCompact_iff_compactSpace.mp (P.compact _)
      exact (((op.preimage (P.continuousInc _)).isClosed_compl).isCompact.image continuous_subtype_val).isClosed
    let V := interior (P.star i x.val) \ (⋃ j, bad j)
    have vOpen : IsOpen V := isOpen_interior.sdiff (isClosed_iUnion_of_finite closed)
    have vMem : x.val ∈ V := by
      refine ⟨stars.fills i x.val x.property,?_⟩
      intro no
      obtain ⟨j,y,hy,eq⟩ := mem_iUnion.mp no
      apply hy
      change P.inc j.val y ∈ U
      rwa [← (P.same.mpr ⟨eq.symm,j.property⟩ : P.inc i x = P.inc j.val y)]
    apply Filter.mem_of_superset (vOpen.mem_nhds vMem)
    rintro y ⟨inside,except⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (interior_subset inside : y ∈ P.star i x.val)
    let p : P.body j.val := ⟨y,hj⟩
    refine ⟨P.inc j.val p,?_,rfl⟩
    by_contra outside
    exact except (mem_iUnion.mpr ⟨j,p,outside,rfl⟩)

theorem localDevelop (stars : P.LocalStars) : IsLocalHomeomorph P.develop := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro z
  induction z using Quotient.inductionOn with | _ a =>
    obtain ⟨i,x⟩ := a
    obtain ⟨U,op,hx,agree⟩ := stars.agrees i x.val x.property
    let V := P.tube (P.labels i x.val) ∩ P.develop ⁻¹' U
    have vOpen : IsOpen V := (P.openTube _).inter (op.preimage P.continuousDevelop)
    refine ⟨V,vOpen.mem_nhds ⟨P.labels_mem i x,hx⟩,?_⟩
    apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (P.continuousDevelop.comp continuous_subtype_val) _ ((P.openDevelop stars).restrict vOpen)
    have inj (a b : P.Space) : a ∈ V → b ∈ V → P.develop a=P.develop b → a=b := by
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          obtain ⟨j,y⟩ := a; obtain ⟨k,z⟩ := b
          intro ha hb eq
          change y.val=z.val at eq
          apply P.same.mpr
          exact ⟨eq,agree j (P.tubeLabel ha.1) k (P.tubeLabel hb.1) y.val ha.2 y.property (eq ▸ z.property)⟩
    exact fun a b eq => Subtype.ext (inj a.val b.val a.property b.property eq)

def Joins (i j : I) := (P.contact i j).Nonempty
theorem preconnected (i : I) (p : P.body i) (conn : ∀ j, IsPreconnected (P.body j))
    (reach : ∀ j, Relation.ReflTransGen P.Joins i j) : PreconnectedSpace P.Space := by
  let z := P.inc i p
  have piece (j : I) : IsPreconnected (range (P.inc j)) := by
    letI := isPreconnected_iff_preconnectedSpace.mp (conn j)
    exact isPreconnected_range (P.continuousInc _)
  have subset (j : I) : range (P.inc j) ⊆ connectedComponent z := by
    induction reach j with
    | refl => exact (piece i).subset_connectedComponent ⟨p,rfl⟩
    | @tail k l _ edge ih =>
      obtain ⟨y,hy⟩ := edge
      let a : P.body k := ⟨y,(P.inside hy).1⟩
      let b : P.body l := ⟨y,(P.inside hy).2⟩
      have eq : P.inc k a = P.inc l b := P.same.mpr ⟨rfl,hy⟩
      have joined : P.inc l b ∈ connectedComponent z := eq ▸ ih ⟨a,rfl⟩
      rw [connectedComponent_eq joined]
      exact (piece l).subset_connectedComponent ⟨b,rfl⟩
  have all : connectedComponent z = univ := eq_univ_of_forall (fun x => by
    induction x using Quotient.inductionOn with | _ a => exact subset a.1 ⟨a.2,rfl⟩)
  exact ⟨all ▸ isPreconnected_connectedComponent⟩

#print axioms localDevelop
#print axioms preconnected
end Census.PanelDevelopment.Panels
