import KleinDevelopment
/-! Gluing compact placed pieces with different shapes. Contacts refer to
specified identifications in the lifted flag system. Distinct labels may
develop on top of one another before the global argument. -/
namespace Census.PanelDevelopment
open Set Geometry Topology
structure Panels (I : Type*) where
  body : I → Set Point
  compact : ∀ i, IsCompact (body i)
  contact : I → I → Set Point
  closed : ∀ i j, IsClosed (contact i j)
  inside : ∀ {i j}, contact i j ⊆ body i ∩ body j
  refl : ∀ i, body i ⊆ contact i i
  symm : ∀ {i j x}, x ∈ contact i j → x ∈ contact j i
  trans : ∀ {i j k x}, x ∈ contact i j → x ∈ contact j k → x ∈ contact i k
  finiteNeighbors : ∀ i, {j | (contact i j).Nonempty}.Finite

namespace Panels
variable {I : Type*} (P : Panels I)
abbrev Piece := (i : I) × P.body i
def relation : Setoid P.Piece where
  r a b := a.2.val=b.2.val ∧ a.2.val ∈ P.contact a.1 b.1
  iseqv := ⟨fun a => ⟨rfl,P.refl _ a.2.property⟩,
    fun {_ _} h => ⟨h.1.symm,h.1 ▸ P.symm h.2⟩,
    fun {_ _ _} h k => ⟨h.1.trans k.1,P.trans h.2 (h.1.symm ▸ k.2)⟩⟩
abbrev Space := Quotient P.relation
def q : P.Piece → P.Space := Quotient.mk _
def inc (i : I) (x : P.body i) := P.q ⟨i,x⟩
theorem same {i j} {x : P.body i} {y : P.body j} :
    P.inc i x = P.inc j y ↔ x.val=y.val ∧ x.val ∈ P.contact i j := Quotient.eq
def develop : P.Space → Point := Quotient.lift (fun a : P.Piece => a.2.val) (fun _ _ h => h.1)
@[simp] theorem at_inc (i) (x : P.body i) : P.develop (P.inc i x)=x.val := rfl
theorem continuousInc (i) : Continuous (P.inc i) := continuous_quotient_mk'.comp continuous_sigmaMk
theorem continuousDevelop : Continuous P.develop :=
  (continuous_sigma (fun _ => continuous_subtype_val)).quotient_lift _

/-- Closedness of the quotient map is a finite calculation on each source
summand, even for infinitely many mutually overlapping developed sheets. -/
theorem closedQuotient : IsClosedMap P.q := by
  classical
  intro C hC
  apply isClosed_coinduced.mpr
  apply isClosed_sigma_iff.mpr
  intro i
  let J := {j : I // (P.contact i j).Nonempty}
  letI : Fintype J := (P.finiteNeighbors i).fintype
  let coords (j : I) := Subtype.val '' ((Sigma.mk (β := fun i => ↥(P.body i)) j : P.body j → P.Piece) ⁻¹' C)
  have cls (j : I) : IsClosed (coords j) := by
    letI : CompactSpace (P.body j) := isCompact_iff_compactSpace.mp (P.compact j)
    exact ((hC.preimage continuous_sigmaMk).isCompact.image continuous_subtype_val).isClosed
  have eq : (Sigma.mk (β := fun i => ↥(P.body i)) i) ⁻¹' (P.q ⁻¹' (P.q '' C)) =
      ⋃ j : J, Subtype.val ⁻¹' (P.contact i j.val ∩ coords j.val) := by
    ext x
    constructor
    · rintro ⟨⟨j,y⟩,hy,e⟩
      obtain ⟨eq,ct⟩ := P.same.mp e.symm
      exact mem_iUnion.mpr ⟨⟨j,x.val,ct⟩,ct,y,hy,eq.symm⟩
    · intro h
      obtain ⟨j,ct,y,hy,eq⟩ := mem_iUnion.mp h
      exact ⟨⟨j.val,y⟩,hy,(P.same.mpr ⟨eq.symm,ct⟩).symm⟩
  change IsClosed ((Sigma.mk (β := fun i => ↥(P.body i)) i) ⁻¹' (P.q ⁻¹' (P.q '' C)))
  rw [eq]; exact isClosed_iUnion_of_finite (fun j => ((P.closed i j).inter (cls j)).preimage continuous_subtype_val)

def labels (i : I) (x : Point) : Set I := {j | x ∈ P.contact i j}
theorem finiteLabels (i : I) (x : Point) : (P.labels i x).Finite :=
  (P.finiteNeighbors i).subset (fun _ h => ⟨x,h⟩)

/-- Every representative of a point in this open set must have an allowed
label. This uses closedness of the quotient map, not ambient discreteness. -/
def tube (J : Set I) : Set P.Space := (P.q '' {a : P.Piece | a.1 ∉ J})ᶜ
theorem openTube (J : Set I) : IsOpen (P.tube J) := by
  apply isOpen_compl_iff.mpr
  apply P.closedQuotient
  apply isClosed_sigma_iff.mpr
  intro i
  by_cases h : i ∈ J
  · convert isClosed_empty using 1; ext x; simp [h]
  · convert isClosed_univ using 1; ext x; simp [h]
theorem labels_mem (i : I) (x : P.body i) : P.inc i x ∈ P.tube (P.labels i x.val) := by
  rintro ⟨⟨j,y⟩,bad,e⟩
  exact bad (P.same.mp e.symm).2
theorem tubeLabel {J : Set I} {i : I} {x : P.body i} (h : P.inc i x ∈ P.tube J) : i ∈ J :=
  by_contra (fun no => h ⟨⟨i,x⟩,no,rfl⟩)

instance hausdorff : T2Space P.Space := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      obtain ⟨i,x⟩ := a
      obtain ⟨j,y⟩ := b
      intro ne
      by_cases e : x.val=y.val
      · let U := P.labels i x.val
        let V := P.labels j y.val
        refine ⟨P.tube U,P.tube V,P.openTube _,P.openTube _,P.labels_mem _ _,P.labels_mem _ _,?_⟩
        apply disjoint_left.mpr
        intro z
        induction z using Quotient.inductionOn with | _ a =>
          obtain ⟨k,t⟩ := a; intro u v
          have a : x.val ∈ P.contact i k := P.tubeLabel (i:=k) (x:=t) u
          have b : y.val ∈ P.contact j k := P.tubeLabel (i:=k) (x:=t) v
          exact ne (P.same.mpr ⟨e,P.trans a (e.symm ▸ P.symm b)⟩)
      · obtain ⟨U,V,ou,ov,hx,hy,d⟩ := t2_separation e
        exact ⟨P.develop ⁻¹' U,P.develop ⁻¹' V,ou.preimage P.continuousDevelop,ov.preimage P.continuousDevelop,
          hx,hy,d.preimage _⟩

#print axioms closedQuotient
#print axioms hausdorff
end Panels
end Census.PanelDevelopment
