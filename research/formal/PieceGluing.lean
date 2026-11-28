import SiteChart
namespace Census.PieceGluing
open Set

variable {I X : Type*}
abbrev Piece (D : I → Set X) := (i : I) × D i
def Seam (D : I → Set X) (adj : I → I → Prop) (a b : Piece D) :=
  a.2.val = b.2.val ∧ adj a.1 b.1
abbrev Space (D : I → Set X) (adj : I → I → Prop) := Quot (Seam D adj)
def develop (D : I → Set X) (adj : I → I → Prop) : Space D adj → X :=
  Quot.lift (fun a => a.2.val) (fun _ _ h => h.1)
def includeAt (D : I → Set X) (adj : I → I → Prop) (i : I) (x : X) (h : x ∈ D i) :
    Space D adj := Quot.mk _ ⟨i,⟨x,h⟩⟩

/-- Edge paths in the graph of the pieces containing a particular point. -/
inductive Gallery (D : I → Set X) (adj : I → I → Prop) (x : X) : I → I → Prop
  | stay (i : I) : Gallery D adj x i i
  | cross {i j} : x ∈ D i → x ∈ D j → adj i j → Gallery D adj x i j
  | join {i j k} : Gallery D adj x i j → Gallery D adj x j k → Gallery D adj x i k

theorem Gallery.map {D : I → Set X} {adj : I → I → Prop} {x : X} {i j : I}
    (h : Gallery D adj x i j) (f : I → I) {y : X}
    (whereAt : ∀ i, x ∈ D i → y ∈ D (f i)) (edge : ∀ i j, adj i j → adj (f i) (f j)) :
    Gallery D adj y (f i) (f j) := by
  induction h with
  | stay => exact .stay _
  | cross a b c => exact .cross (whereAt _ a) (whereAt _ b) (edge _ _ c)
  | join _ _ a b => exact .join a b

theorem Gallery.identifies {D : I → Set X} {adj : I → I → Prop} {x : X} {i j : I}
    (g : Gallery D adj x i j) (hi : x ∈ D i) (hj : x ∈ D j) :
    includeAt D adj i x hi = includeAt D adj j x hj := by
  have aux {a b : I} (p : Gallery D adj x a b) :
      ∀ ha : x ∈ D a, ∃ hb : x ∈ D b, includeAt D adj a x ha = includeAt D adj b x hb := by
    induction p with
    | stay => exact fun ha => ⟨ha,rfl⟩
    | cross ha hb edge => exact fun _ => ⟨hb,Quot.sound ⟨rfl,edge⟩⟩
    | join _ _ t u =>
      intro h
      obtain ⟨m,hm⟩ := t h
      obtain ⟨n,hn⟩ := u m
      exact ⟨n,hm.trans hn⟩
  exact (aux g hi).choose_spec

theorem develop_bijective {D : I → Set X} {adj : I → I → Prop}
    (covers : ∀ x, ∃ i, x ∈ D i)
    (galleries : ∀ x i j, x ∈ D i → x ∈ D j → Gallery D adj x i j) :
    Function.Bijective (develop D adj) := by
  constructor
  · intro a b
    induction a using Quot.inductionOn with | _ a =>
      induction b using Quot.inductionOn with | _ b =>
        rcases a with ⟨i,x,hx⟩; rcases b with ⟨j,y,hy⟩
        intro eq; change x=y at eq; subst y
        exact (galleries x i j hx hy).identifies hx hy
  · intro x; obtain ⟨i,hi⟩ := covers x; exact ⟨includeAt D adj i x hi,rfl⟩

/-- The source has its own sum-and-quotient topology. The inverse is continuous
by locally finite closed pasting on the geometric domains. -/
noncomputable def chart [TopologicalSpace X] {D : I → Set X} {adj : I → I → Prop}
    (closed : ∀ i, IsClosed (D i)) (lf : LocallyFinite D) (cover : ∀ x, ∃ i, x ∈ D i)
    (galleries : ∀ x i j, x ∈ D i → x ∈ D j → Gallery D adj x i j) : Space D adj ≃ₜ X := by
  let e := Equiv.ofBijective (develop D adj) (develop_bijective cover galleries)
  refine ⟨e,continuous_quot_lift _ (continuous_sigma fun _ => continuous_subtype_val),?_⟩
  have un : ⋃ i, D i = univ := eq_univ_of_forall (fun x => mem_iUnion.mpr (cover x))
  apply lf.continuous un closed
  intro i; rw [continuousOn_iff_continuous_restrict]
  have eq : (D i).restrict e.symm = fun x => includeAt D adj i x.val x.property := by
    funext x; apply e.injective; exact e.apply_symm_apply x.val
  change Continuous ((D i).restrict e.symm); rw [eq]
  exact continuous_quot_mk.comp (continuous_sigmaMk (σ := fun j => D j) (i := i))
#print axioms chart
end Census.PieceGluing
