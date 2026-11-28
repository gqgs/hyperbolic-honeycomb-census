import SolidDiameters
import Mathlib.Topology.Compactness.LocallyFinite

/-! Reassembling the three coarse solids from developed chambers. -/
namespace Census.RealizationTransfer
open Geometry Set SiteSolids

/-- The allowed ambient changes of frame. No faithfulness or freeness is required. -/
structure Frames where
  member : Motion → Prop
  one : member Motion.id
  comp : ∀ {g h}, member g → member h → member (g.then h)
  inv : ∀ {g}, member g → member g.inv

variable {I : Type*} {F : Setup I}
noncomputable abbrev base (v : F.Valid) := cell (motion v) F.kind
def orbit (W : Frames) (v : F.Valid) : Family :=
  {A | ∃ g, W.member g ∧ ∃ i, A = g.toEquiv '' base v i}

theorem base_mem (W : Frames) (v : F.Valid) (i : I) : base v i ∈ orbit W v :=
  ⟨Motion.id,W.one,i,by simp [Motion.id]⟩

theorem image_mem (W : Frames) (v : F.Valid) {g} (hg : W.member g)
    {A : Cell} (ha : A ∈ orbit W v) : g.toEquiv '' A ∈ orbit W v := by
  obtain ⟨h,hm,i,rfl⟩ := ha
  exact ⟨h.then g,W.comp hm hg,i,by simp [Motion.then,image_image]⟩

theorem orbit_maps (W : Frames) (v : F.Valid) {g} (hg : W.member g) :
    maps g (orbit W v) (orbit W v) := by
  intro A
  refine ⟨image_mem W v hg,fun h => ?_⟩
  simpa [Motion.inv] using image_mem W v (W.inv hg) h

theorem orbit_copy (v : F.Valid) (g : Motion) (i : I) :
    modelCopy (g.toEquiv '' base v i) (F.kind i) ((motion v i).then g) := by
  simp [modelCopy,cell,Motion.then,image_image]

/-- Every seed of every *finite* root prototype has a word carrying the root to it. -/
def SeedWords (W : Frames) (v : F.Valid) : Prop :=
  ∀ i (z : Z3) (hz : z ∈ sites (F.kind i)), ∃ g, W.member g ∧
    g.toEquiv origin = (motion v i).toEquiv (placedSite _ z hz)

theorem site_reached (W : Frames) (v : F.Valid) (words : SeedWords W v)
    {x} (hx : site (orbit W v) x) : ∃ g, W.member g ∧ g.toEquiv origin = x := by
  obtain ⟨A,⟨g,hg,i,rfl⟩,j,hj⟩ := hx
  obtain ⟨_,p,⟨z,hz,hp⟩,rfl⟩ := (intrinsicCorners (orbit_copy v g i) j x).mp hj
  obtain ⟨s,hs,eq⟩ := words i z hz
  have ep : p = placedSite _ z hz := Subtype.ext hp
  exact ⟨s.then g,W.comp hs hg,by simp [Motion.then,eq,ep]⟩

theorem transitive (W : Frames) (v : F.Valid) (words : SeedWords W v) :
    ∀ x, site (orbit W v) x → ∀ y, site (orbit W v) y →
      ∃ g, maps g (orbit W v) (orbit W v) ∧ g.toEquiv x = y := by
  intro x hx y hy
  obtain ⟨g,hg,rfl⟩ := site_reached W v words hx
  obtain ⟨h,hh,rfl⟩ := site_reached W v words hy
  exact ⟨g.inv.then h,orbit_maps W v (W.comp (W.inv hg) hh),by simp [Motion.inv,Motion.then]⟩

theorem rootCorner (v : F.Valid) (i : I) : corner (F.kind i) (base v i) origin := by
  obtain ⟨p,hp,h⟩ := seed_zero v i
  exact ⟨motion v i,rfl,p,hp,h⟩

theorem corner_mem {k A x} (h : corner k A x) : x ∈ A := by
  obtain ⟨g,rfl,p,hp,rfl⟩ := h
  exact ⟨p,seedSolid hp,rfl⟩

/-- Transport the actual incident-cell subtype, including the type of each solid. -/
noncomputable def moveCorners (W : Frames) (v : F.Valid) {g} (hg : W.member g)
    (x : Point) (k : Kind) :
    {A : Cell // A ∈ orbit W v ∧ corner k A x} ≃
      {A : Cell // A ∈ orbit W v ∧ corner k A (g.toEquiv x)} where
  toFun A := ⟨g.toEquiv '' A.val,image_mem W v hg A.property.1,corner_transport A.property.2⟩
  invFun A := ⟨g.inv.toEquiv '' A.val,image_mem W v (W.inv hg) A.property.1,by
    simpa [Motion.inv] using corner_transport (g:=g.inv) A.property.2⟩
  left_inv A := Subtype.ext (by simp [Motion.inv])
  right_inv A := Subtype.ext (by simp [Motion.inv])

/-- Incidence at any geometric site follows from enumeration of root chambers. -/
theorem incidence [Fintype I] (W : Frames) (v : F.Valid) (fan : F.fan.Certificate)
    (words : SeedWords W v)
    (root : ∀ A ∈ orbit W v, origin ∈ A → ∃ i, A = base v i)
    (counts : ∀ k, Fintype.card {i // F.kind i = k} = inventory k)
    {x : Point} (hx : site (orbit W v) x) (k : Kind) :
    Nonempty ({A : Cell // A ∈ orbit W v ∧ corner k A x} ≃ Fin (inventory k)) := by
  classical
  obtain ⟨g,hg,rfl⟩ := site_reached W v words hx
  let f (i : {i // F.kind i = k}) : {A : Cell // A ∈ orbit W v ∧ corner k A origin} :=
    ⟨base v i.val,base_mem W v i.val,by simpa only [i.property] using rootCorner v i.val⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      exact Subtype.ext (cells_distinct v fan (congrArg Subtype.val eq))
    · intro A
      obtain ⟨i,eq⟩ := root _ A.property.1 (corner_mem A.property.2)
      have c : corner k (base v i) origin := eq ▸ A.property.2
      have kind := ((intrinsicCorners (show modelCopy (base v i) (F.kind i) (motion v i) from rfl) k origin).mp c).1
      exact ⟨⟨i,kind.symm⟩,Subtype.ext eq.symm⟩
  let n := (Fintype.equivFin {i // F.kind i = k}).trans
    (finCongr (counts k))
  exact ⟨((moveCorners W v hg origin k).symm.trans (Equiv.ofBijective f bij).symm).trans n⟩

#print axioms transitive
#print axioms incidence
end Census.RealizationTransfer
