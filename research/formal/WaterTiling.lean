import SolidDiameters
import WaterInventory
namespace Census.Waterman
open Geometry Set SiteSolids

theorem locatedRoot : located root = origin := by
  apply flat_inj
  norm_num [flat,xyz,origin,located,project,castH,castT,root]

theorem orbitCopy (us : List Dir) (f : Fin 56) : modelCopy (orbitCell us f) (setup4.kind f)
    ((motion physical f).then (word us).motion) := by
  unfold modelCopy orbitCell cell Motion.then; rw [Set.image_image]; rfl

theorem cornerInside {A : Cell} {k : Kind} {x : Point} (hx : corner k A x) : x ∈ A := by
  obtain ⟨g,eq,p,hp,rfl⟩ := hx; rw [eq]; exact ⟨p,seedSolid hp,rfl⟩

theorem siteLocated {x : Point} (h : site family x) : ∃ s : Site, located s = x := by
  obtain ⟨A,⟨us,f,rfl⟩,k,hx⟩ := h
  obtain ⟨_,p,hp,rfl⟩ := (intrinsicCorners (orbitCopy us f) k x).mp hx
  have localSeed : (motion physical f).toEquiv p ∈ placedSeeds physical f := ⟨p,hp,rfl⟩
  rw [placed_eq_nearest] at localSeed
  obtain ⟨s,_,eq⟩ := localSeed
  refine ⟨(word us).site s,?_⟩
  change located ((word us).site s) = (word us).motion.toEquiv ((motion physical f).toEquiv p)
  rw [← eq,wordLocated]

theorem baseCorner (k : Kind) (f : Fin 56) : corner k (baseCell f) origin ↔ setup4.kind f = k := by
  rw [intrinsicCorners (show modelCopy (baseCell f) (setup4.kind f) (motion physical f) from rfl)]
  exact ⟨fun h => h.1.symm,fun h => ⟨h.symm,seed_zero physical f⟩⟩

abbrev Corners (x : Point) (k : Kind) := {A : Cell // A ∈ family ∧ corner k A x}
theorem labelCard (k : Kind) : Fintype.card {f : Fin 56 // setup4.kind f = k} = inventory k := by
  cases k <;> decide +kernel

noncomputable def rootInventory (k : Kind) : Corners origin k ≃ Fin (inventory k) := by
  let send (f : {f : Fin 56 // setup4.kind f = k}) : Corners origin k :=
    ⟨baseCell f.val,baseMem f.val,(baseCorner _ _).mpr f.property⟩
  have bij : Function.Bijective send := by
    constructor
    · intro a b eq; apply Subtype.ext
      apply cells_distinct physical SiteFan.cert4
      exact congrArg Subtype.val eq
    · rintro ⟨A,ha,hx⟩
      obtain ⟨f,rfl⟩ := rootCells A ha (cornerInside hx)
      exact ⟨⟨f,(baseCorner _ _).mp hx⟩,rfl⟩
  exact (Equiv.ofBijective send bij).symm.trans (Fintype.equivFinOfCardEq (labelCard k))

noncomputable def transportInventory (g : Motion) (pres : maps g family family) (x : Point) (k : Kind) :
    Corners x k ≃ Corners (g.toEquiv x) k where
  toFun a := ⟨g.toEquiv '' a.val,(pres a.val).mp a.property.1,corner_transport a.property.2⟩
  invFun a := ⟨g.toEquiv.symm '' a.val,(maps_inv pres a.val).mp a.property.1,by
    have h := corner_transport (g:=g.inv) a.property.2
    change corner k (g.toEquiv.symm '' a.val) (g.toEquiv.symm (g.toEquiv x)) at h
    simpa using h⟩
  left_inv a := Subtype.ext (g.toEquiv.symm_image_image a.val)
  right_inv a := Subtype.ext (g.toEquiv.image_symm_image a.val)

/-- This is an unconditional inhabitant of the paper's extensional geometric
type, including *arbitrary* ambient model-copy witnesses in its corner field. -/
theorem watermanEligible : Eligible family where
  models := familyModels
  covers x := by
    obtain ⟨us,f,hx⟩ := orbitCovers x
    exact ⟨_,⟨us,f,rfl⟩,hx⟩
  faceToFace a ha b hb := familyFaces a b ha hb
  locallyFinite := boundedCellCount
  incidence x hx k := by
    obtain ⟨s,rfl⟩ := siteLocated hx
    obtain ⟨g,hg,eq⟩ := latticeTransitive root s
    rw [locatedRoot] at eq
    rw [← eq]
    exact ⟨(transportInventory g hg origin k).symm.trans (rootInventory k)⟩
  vertexTransitive x hx y hy := by
    obtain ⟨s,rfl⟩ := siteLocated hx
    obtain ⟨t,rfl⟩ := siteLocated hy
    exact latticeTransitive s t

theorem locatedIff (x : Point) : site family x ↔ ∃ s : Site, located s = x := by
  constructor
  · exact siteLocated
  · rintro ⟨s,rfl⟩
    obtain ⟨g,pres,eq⟩ := latticeTransitive root s
    rw [locatedRoot] at eq
    have hx := (baseCorner (setup4.kind 0) 0).mpr rfl
    rw [← eq]
    exact ⟨_,(pres _).mp (baseMem 0),_,corner_transport hx⟩

def watermanTiling : Tiling := ⟨family,watermanEligible⟩

#print axioms rootInventory
#print axioms watermanEligible
#print axioms locatedIff
end Census.Waterman
