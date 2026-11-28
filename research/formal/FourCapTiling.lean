import FourCapNearestCells
import FourCapSpans
import FourCapChamberCover
import FourCapPrimalCoverage
import ChamberProper
import SolidDiameters

/-! The alternating four-cap family consists of all mirror-group images of the
five full-dimensional chamber-corner solids. The root incidence theorem is
extensional, allowing every group word and every marking of every solid. -/
namespace Census.FourCap
open Geometry Set SiteSolids Projective FourCapPrimal
set_option maxRecDepth 4000

noncomputable def frame (g : system.G) : Motion := ⟨g.val,system.metric g⟩
noncomputable def generator (i : Fin 6) : system.G := ⟨system.perm i,Subgroup.subset_closure ⟨i,rfl⟩⟩
noncomputable def frameWord : List (Fin 6) → system.G
  | [] => 1
  | i :: w => generator i * frameWord w

theorem frameWord_apply (w : List (Fin 6)) (p : Point) :
    (frameWord w).val p = PrimalOrbit.word action w p := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (action i) ih

noncomputable abbrev prototype (b : Fin 5) := actualCell (baseFace b)
noncomputable abbrev translate (g : system.G) (b : Fin 5) : Cell := g.val '' prototype b
def family : Family := {A | ∃ (g : system.G) (b : Fin 5), A = translate g b}

private theorem image_mul (g h : system.G) (T : Set Point) :
    g.val '' (h.val '' T) = (g*h).val '' T := by rw [image_image]; rfl

theorem family_maps (g : system.G) : maps (frame g) family family := by
  have forward (h : system.G) {A} (ha : A ∈ family) : h.val '' A ∈ family := by
    obtain ⟨a,b,rfl⟩ := ha
    exact ⟨h*a,b,image_mul h a _⟩
  intro A
  refine ⟨forward g,fun h => ?_⟩
  have back := forward g⁻¹ h
  change g.val.symm '' (g.val '' A) ∈ family at back
  simpa only [Equiv.symm_image_image] using back

theorem prototype_mem (b : Fin 5) : prototype b ∈ family := ⟨1,b,by simp [translate]⟩

theorem actual_mem (f : Fin 56) : actualCell f ∈ family := by
  obtain ⟨b,w,_,e⟩ := everyCell f
  refine ⟨frameWord w,b,?_⟩
  rw [e,← baseCell_eq_residueHull]
  exact congrArg (fun fn : Point → Point => fn '' prototype b) (funext (frameWord_apply w)).symm

theorem translateModel (g : system.G) (b : Fin 5) :
    modelCopy (translate g b) (setup5.kind (baseFace b))
      (((motion physical (baseFace b)).then antipode).then (frame g)) := by
  change g.val '' actualCell (baseFace b) = _
  rw [actualModel (baseFace b),image_image]; rfl

theorem familyCover (x : Point) : ∃ A ∈ family, x ∈ A := by
  obtain ⟨g,p,rfl⟩ := cover x
  obtain ⟨r,hr⟩ := chamber_in_flags p.val p.property
  exact ⟨translate g (flagBase r),⟨g,flagBase r,rfl⟩,⟨_,flag_inside r hr,rfl⟩⟩

noncomputable def circumsphere (g : system.G) (b : Fin 5) : Delaunay.Sphere sites :=
  let c := g.val (cornerPoint (baseCorner b))
  ⟨c,(nearestNonempty c).choose,(nearestNonempty c).choose_spec⟩

theorem sphere_tile (g : system.G) (b : Fin 5) :
    (circumsphere g b).tile = translate g b := (baseTranslated g b).symm

theorem labelled_sphere (A : Cell) (ha : A ∈ family) :
    ∃ (s : Delaunay.Sphere sites), s.tile = A ∧ s.vertices.Finite ∧ Delaunay.Sphere.Spans s.tile := by
  obtain ⟨g,b,rfl⟩ := ha
  exact ⟨circumsphere g b,sphere_tile g b,nearestFinite _,(sphere_tile g b).symm ▸ sphereSpans g (baseFace b)⟩

theorem familyFaces (A : Cell) (ha : A ∈ family) (B : Cell) (hb : B ∈ family) (ne : A ≠ B) :
    A ∩ B = ∅ ∨ (face A (A ∩ B) ∧ face B (A ∩ B)) := by
  obtain ⟨a,rfl,fa,spanA⟩ := labelled_sphere A ha
  obtain ⟨b,rfl,fb,spanB⟩ := labelled_sphere B hb
  rcases (a.tile ∩ b.tile).eq_empty_or_nonempty with empty | meet
  · exact Or.inl empty
  · exact Or.inr ⟨a.faceOf b fa spanA ne meet,by
      rw [inter_comm]
      exact b.faceOf a fb spanB ne.symm (by rwa [inter_comm])⟩

theorem passive_image (w : List (Fin 6)) (pass : ∀ i ∈ w, i ∈ ([3,4,5] : List (Fin 6)))
    (f : Fin 56) : ∃ t, PrimalOrbit.word action w '' actualCell f = actualCell t := by
  induction w with
  | nil => exact ⟨f,by simp [PrimalOrbit.word]⟩
  | cons i w ih =>
    obtain ⟨t,eq⟩ := ih (fun j hj => pass j (List.mem_cons_of_mem _ hj))
    have hi := pass i (List.mem_cons_self ..)
    have index : ∀ i : Fin 6, i ∈ ([3,4,5] : List (Fin 6)) → ∃ j, i = passive j := by decide +kernel
    obtain ⟨j,rfl⟩ := index i hi
    refine ⟨onFace j t,?_⟩
    rw [← passive_cells,← eq,image_image]
    rfl

theorem root_cells (A : Cell) (ha : A ∈ family) (hx : origin ∈ A) : ∃ f, A = actualCell f := by
  obtain ⟨g,b,rfl⟩ := ha
  have member : origin ∈ (circumsphere g b).vertices :=
    ((circumsphere g b).site_mem_tile_iff (nearestFinite _) originSite).mp ((sphere_tile g b).symm ▸ hx)
  obtain ⟨w,pass,eq⟩ := nearestOriginPassive g (corner_mem _) member
  obtain ⟨f,hf⟩ := passive_image w pass (baseFace b)
  refine ⟨f,?_⟩
  have same : (frameWord w).val (cornerPoint (baseCorner b)) = g.val (cornerPoint (baseCorner b)) :=
    (frameWord_apply _ _).trans eq
  have e : translate g b = translate (frameWord w) b := by
    change g.val '' actualCell (baseFace b) = (frameWord w).val '' actualCell (baseFace b)
    rw [baseTranslated,baseTranslated,same]
  exact e.trans ((congrArg (fun fn : Point → Point => fn '' prototype b) (funext (frameWord_apply w))).trans hf)

private theorem antipode_origin : antipode.toEquiv origin = origin := by
  let q : Z4 := four 0 0 0 1
  have rep : PrimalOrbit.Represents origin q := by
    apply PrimalOrbit.represents_flat.mpr
    exact ⟨by decide,by norm_num [q,flat,xyz,origin,keyPoint,four]⟩
  have inv : invertKey q = q := by funext j; fin_cases j <;> decide
  exact PrimalOrbit.represents_unique (inv ▸ invert_rep rep) rep

theorem actualSeeds (f : Fin 56) : seedSet f =
    ((motion physical f).then antipode).toEquiv '' {x | seed (setup5.kind f) x} := by
  rw [seedSet,placedSeeds,image_image]
  rfl

theorem root_corner (k : Kind) (f : Fin 56) : corner k (actualCell f) origin ↔ setup5.kind f = k := by
  rw [intrinsicCorners (actualModel f),← actualSeeds]
  exact ⟨fun h => h.1.symm,fun h => ⟨h.symm,origin,seed_zero physical f,antipode_origin⟩⟩

theorem star_at_origin (A : Cell) : A ∈ family ∧ origin ∈ A ↔ ∃ f, A = actualCell f := by
  constructor
  · rintro ⟨ha,hx⟩; exact root_cells A ha hx
  · rintro ⟨f,rfl⟩
    obtain ⟨g,e,x,hx,h⟩ := (root_corner _ f).mpr rfl
    exact ⟨actual_mem f,e ▸ ⟨x,seedSolid hx,h⟩⟩

theorem geometric_site {x : Point} (hx : site family x) : x ∈ sites := by
  obtain ⟨A,⟨g,b,rfl⟩,k,c⟩ := hx
  obtain ⟨_,p,hp,rfl⟩ := (intrinsicCorners (translateModel g b) _ _).mp c
  let f := baseFace b
  have atSeed : ((motion physical f).then antipode).toEquiv p ∈ seedSet f :=
    (actualSeeds f).symm ▸ ⟨p,hp,rfl⟩
  change _ ∈ seedSet (baseFace b) at atSeed
  have nearestBase : nearest (cornerPoint (baseCorner b)) =
      PrimalOrbit.orbit action (table (baseCorner b)).mirrors origin := nearestCorner _
  rw [baseSeeds_eq_orbit,← nearestBase] at atSeed
  obtain ⟨h,eh⟩ := atSeed.1
  exact ⟨g*h,congrArg g.val eh⟩

theorem site_iff (x : Point) : site family x ↔ x ∈ sites := by
  refine ⟨geometric_site,?_⟩
  rintro ⟨g,rfl⟩
  have h := (root_corner (setup5.kind 0) 0).mpr rfl
  exact ⟨_,(family_maps g _).mp (actual_mem 0),_,corner_transport (g:=frame g) h⟩

theorem root_inventory (k : Kind) :
    Nonempty ({A : Cell // A ∈ family ∧ corner k A origin} ≃ Fin (inventory k)) := by
  classical
  let send (i : {i : Fin 56 // setup5.kind i = k}) : {A : Cell // A ∈ family ∧ corner k A origin} :=
    ⟨actualCell i.val,actual_mem i.val,(root_corner _ _).mpr i.property⟩
  have bij : Function.Bijective send := by
    constructor
    · intro a b h
      exact Subtype.ext (distinctCells (congrArg Subtype.val h))
    · rintro ⟨A,ha,cornerA⟩
      have inside : origin ∈ A := by
        obtain ⟨g,e,x,hx,h⟩ := cornerA
        exact e ▸ ⟨x,seedSolid hx,h⟩
      obtain ⟨f,rfl⟩ := root_cells _ ha inside
      exact ⟨⟨f,(root_corner _ _).mp cornerA⟩,rfl⟩
  have count : Fintype.card {i : Fin 56 // setup5.kind i = k} = inventory k := by cases k <;> decide +kernel
  exact ⟨(Equiv.ofBijective send bij).symm.trans (Fintype.equivFinOfCardEq count)⟩

noncomputable def moveCorners (g : system.G) (k : Kind) :
    {A : Cell // A ∈ family ∧ corner k A origin} ≃
    {A : Cell // A ∈ family ∧ corner k A (g.val origin)} where
  toFun A := ⟨g.val '' A.val,(family_maps g A.val).mp A.property.1,corner_transport (g:=frame g) A.property.2⟩
  invFun A := ⟨(g⁻¹).val '' A.val,(family_maps g⁻¹ A.val).mp A.property.1,by
    simpa [frame] using corner_transport (g:=frame g⁻¹) A.property.2⟩
  left_inv A := Subtype.ext (g.val.symm_image_image A.val)
  right_inv A := Subtype.ext (g.val.image_symm_image A.val)

theorem familyBounded (R : ℝ) :
    {A | A ∈ family ∧ ∃ x ∈ A, coshSq origin x ≤ R}.Finite := by
  classical
  let K := {x : Point | coshSq origin x ≤ R}
  have cp (b : Fin 5) : IsCompact (prototype b) := by
    change IsCompact (actualCell (baseFace b))
    rw [actualModel]
    exact (compactSolid _).image (Motion.continuous _)
  let good (b : Fin 5) := {g : system.G | (translate g b ∩ K).Nonempty}
  have finite (b : Fin 5) : (good b).Finite :=
    system.atlas.finiteTranslates root compactBody data labels (cp b) (ChamberNearest.Klein.compactCoshSublevel _ _)
  refine (Set.finite_iUnion (fun b => (finite b).image (fun g => translate g b))).subset ?_
  rintro A ⟨⟨g,b,rfl⟩,x,hx,hr⟩
  exact Set.mem_iUnion.mpr ⟨b,g,⟨x,hx,hr⟩,rfl⟩

/-- Actual vertex-transitive tiling in the extensional Klein geometry of the census. -/
theorem fourCapEligible : Eligible family where
  models := by rintro A ⟨g,b,rfl⟩; exact ⟨_,_,translateModel g b⟩
  covers := familyCover
  faceToFace := familyFaces
  locallyFinite := familyBounded
  incidence x hx k := by
    obtain ⟨g,rfl⟩ := geometric_site hx
    exact ⟨(moveCorners g k).symm.trans (root_inventory k).some⟩
  vertexTransitive x hx y hy := by
    obtain ⟨g,rfl⟩ := geometric_site hx
    obtain ⟨h,rfl⟩ := geometric_site hy
    exact ⟨frame (h*g⁻¹),family_maps _,by simp [frame]⟩

def fourCapTiling : Tiling := ⟨family,fourCapEligible⟩
#print axioms star_at_origin
#print axioms fourCapEligible
end Census.FourCap
