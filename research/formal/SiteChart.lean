import SiteFan
import Mathlib.Topology.LocallyFinite
import AmbientCompact

namespace Census.SiteFan.Data
open Set
variable {I X : Type*} (F : Data I) (u : X → XYZ)

/-- One separate copy for each closed sector. The seam generator identifies
only a point on the side opposite k with the very same point in its neighbor. -/
abbrev Piece := (f : I) × {x : X // u x ∈ F.cone f}
def Seam (a b : F.Piece u) : Prop :=
  a.2.val = b.2.val ∧ ∃ k, b.1 = F.across a.1 k ∧ F.coeff a.1 (u a.2.val) k = 0
abbrev Glued := Quot (F.Seam u)
def develop : F.Glued u → X := Quot.lift (fun a => a.2.val) (fun _ _ h => h.1)
def includePiece (i : I) (x : X) (hx : u x ∈ F.cone i) : F.Glued u :=
  Quot.mk _ ⟨i,x,hx⟩

variable {F u}
theorem seamGallery (h : F.Certificate) (x : X) (f g : I)
    (hf : u x ∈ F.cone f) (hg : u x ∈ F.cone g) :
    F.includePiece u f x hf = F.includePiece u g x hg := by
  classical
  by_cases eq : f = g
  · subst g; rfl
  · let k := F.next f g
    have zero := zero_of_shared h hf hg (h.separates f g eq)
    have adj := crosses h hf zero
    have e : F.includePiece u f x hf = F.includePiece u (F.across f k) x adj :=
      Quot.sound (show F.Seam u ⟨f,x,hf⟩ ⟨F.across f k,x,adj⟩ from ⟨rfl,k,rfl,zero⟩)
    exact e.trans (seamGallery h x _ g adj hg)
termination_by F.depth f g
decreasing_by exact h.decreases f g eq

theorem develop_bijective [Fintype I] [Nonempty I] (h : F.Certificate) :
    Function.Bijective (F.develop u) := by
  constructor
  · intro a b
    induction a using Quot.inductionOn with | _ a =>
      induction b using Quot.inductionOn with | _ b =>
        rcases a with ⟨i,x,hx⟩
        rcases b with ⟨j,y,hy⟩
        intro e
        change x = y at e
        subst y
        exact seamGallery h x i j hx hy
  · intro x
    obtain ⟨f,hf⟩ := covers h (u x)
    exact ⟨F.includePiece u f x hf,rfl⟩

/-- The quotient carries the quotient of the sum topology on the separate
closed pieces. Only the ridge identifications enter the equivalence relation. -/
noncomputable def chart [Fintype I] [Nonempty I] [TopologicalSpace X] (h : F.Certificate)
    (hu : Continuous u) : F.Glued u ≃ₜ X := by
  let e := Equiv.ofBijective (F.develop u) (develop_bijective h)
  refine ⟨e,continuous_quot_lift _ (continuous_sigma fun _ => continuous_subtype_val),?_⟩
  let closed (i : I) : Set X := u ⁻¹' F.cone i
  have cover : ⋃ i, closed i = univ := eq_univ_of_forall (fun x =>
    let ⟨i,hi⟩ := covers h (u x); mem_iUnion.mpr ⟨i,hi⟩)
  apply (locallyFinite_of_finite closed).continuous cover (fun i => (coneClosed h i).preimage hu)
  intro i
  rw [continuousOn_iff_continuous_restrict]
  have eq : (closed i).restrict e.symm = fun x => F.includePiece u i x.val x.property := by
    funext x
    apply e.injective
    exact e.apply_symm_apply x.val
  change Continuous ((closed i).restrict e.symm)
  rw [eq]
  exact continuous_quot_mk.comp (continuous_sigmaMk (σ := fun f => {x : X // u x ∈ F.cone f}) (i := i))

@[simp] theorem chart_apply [Fintype I] [Nonempty I] [TopologicalSpace X]
    (h : F.Certificate) (hu : Continuous u) (a : F.Glued u) :
    chart h hu a = F.develop u a := rfl

/-- Actual local hyperbolic coordinate domain, cut by the rays of a certified
site fan. An arbitrary restriction U also permits open coordinate balls. -/
noncomputable def kleinChart [Fintype I] [Nonempty I] (h : F.Certificate)
    (U : Set Geometry.Point) :
    F.Glued (fun x : U => Geometry.flat x.val) ≃ₜ U :=
  chart h (Geometry.flatContinuous.comp continuous_subtype_val)

/-- On each original piece the chart preserves the stated hyperbolic metric
quantity, including across a seam when either representative is chosen. -/
theorem kleinChart_metric [Fintype I] [Nonempty I] (h : F.Certificate) (U : Set Geometry.Point)
    (a b : F.Piece (fun x : U => Geometry.flat x.val)) :
    Geometry.coshSq (kleinChart h U (Quot.mk _ a)).val (kleinChart h U (Quot.mk _ b)).val =
      Geometry.coshSq a.2.val.val b.2.val.val := rfl

#print axioms seamGallery
#print axioms kleinChart
end Census.SiteFan.Data
