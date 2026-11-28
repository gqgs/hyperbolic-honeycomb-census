import FourCapDevelopment
import ChamberNearestFourCap
import ChamberNearestSystem
import ChamberNearestWords
import FourCapPrimalChecks
import DelaunayIntersection

/-! Actual globally nearest points of the origin orbit for the alternating
four-cap chamber. The finite corner tables enter only after the infinite
orbit has been handled by chamber development and strict mirror descent. -/
namespace Census.FourCap
open Geometry Set Projective ChamberNearest FourCapPrimal

def sites : Set Point := range (fun g : system.G => g.val origin)
abbrev nearest (c : Point) := Delaunay.nearest sites c
private theorem incident_eq (c : Point) : nearestData.parabolic c = system.atPoint c := rfl

theorem originSite : origin ∈ sites := ⟨1,rfl⟩

/-- This includes arbitrary chamber points, strata of positive dimension,
and all three types of redundant corner in the Delaunay description. -/
theorem nearestChamber {c : Point} (hc : c ∈ chamber) :
    nearest c = nearestData.atOrbit c origin := by
  letI : PreconnectedSpace system.body := isPreconnected_iff_preconnectedSpace.mp preconnected_chamber
  exact system.atlas.nearestOrbit root compact_chamber data labels nearestData rfl rfl
    (fun i => ⟨⟨system.perm i,Subgroup.subset_closure ⟨i,rfl⟩⟩,rfl⟩) anchor anchor_strict hc

theorem nearestTransport (g : system.G) (c : Point) :
    g.val '' nearest c = nearest (g.val c) := system.atlas.imageNearest origin g c

theorem nearestFinite (c : Point) : (nearest c).Finite := by
  letI : PreconnectedSpace system.body := isPreconnected_iff_preconnectedSpace.mp preconnected_chamber
  have proper := Klein.properMarked (fun g : system.G => g.val '' system.body)
    (fun g => g.val origin) (fun _ => ⟨origin,root.property,rfl⟩)
    discreteChambers c (coshSq c origin)
  exact proper.subset (fun y hy => ⟨hy.1,hy.2 origin originSite⟩)

theorem nearestNonempty (c : Point) : (nearest c).Nonempty := by
  letI : PreconnectedSpace system.body := isPreconnected_iff_preconnectedSpace.mp preconnected_chamber
  obtain ⟨g,z,rfl⟩ := cover c
  change (nearest (g.val z.val)).Nonempty
  rw [← nearestTransport,nearestChamber z.property]
  exact ⟨g.val origin,origin,nearestData.orbitSeed z.val origin,rfl⟩

private theorem tableIncidence : ∀ (c : Fin 8) (i : Fin 6),
    (∃ j, cornerWalls c j = i) ↔ i ∈ (table c).mirrors := by decide +kernel

theorem nearestCorner (c : Fin 8) :
    nearest (cornerPoint c) =
      PrimalOrbit.orbit (fun i x => (mirror i).toEquiv x) (table c).mirrors origin := by
  rw [nearestChamber (corner_mem c)]
  exact nearestData.atOrbit_eq_words _ _ _ (fun i =>
    (corner_incidence i c).trans (tableIncidence c i))

/-- A developed center whose minimizing sites include the origin can be
moved to the same position by a symmetry in the passive residue. -/
theorem nearestOriginFactor (g : system.G) {c : Point} (hc : c ∈ chamber)
    (h : origin ∈ nearest (g.val c)) :
    ∃ k ∈ system.atPoint origin, k c = g.val c := by
  letI : PreconnectedSpace system.body := isPreconnected_iff_preconnectedSpace.mp preconnected_chamber
  rw [← nearestTransport,nearestChamber hc] at h
  obtain ⟨y,⟨t,ht,rfl⟩,he⟩ := h
  exact system.centerFactor root compact_chamber data labels g ⟨t,incident_eq c ▸ ht,he⟩

/-- Word form of the stabilizer factorization, using exactly the three
passive generators (3,4,5) of the registered root link. -/
theorem nearestOriginPassive (g : system.G) {c : Point} (hc : c ∈ chamber)
    (h : origin ∈ nearest (g.val c)) :
    g.val c ∈ PrimalOrbit.orbit (fun i x => (mirror i).toEquiv x) [3,4,5] c := by
  obtain ⟨k,hk,he⟩ := nearestOriginFactor g hc h
  have endCorner : cornerPoint 7 = origin := by
    apply flat_inj
    norm_num [flat,xyz,cornerPoint,cornerVec,cornerNum,origin,four]
    decide +kernel
  have at0 : ∀ i : Fin 6, (∃ j, cornerWalls 7 j = i) ↔ i ∈ ([3,4,5] : List (Fin 6)) := by
    decide +kernel
  have inc (i : Fin 6) : nearestData.gap i origin = 0 ↔ i ∈ ([3,4,5] : List (Fin 6)) := by
    change gap i origin = 0 ↔ _
    rw [← endCorner]
    exact (corner_incidence i 7).trans (at0 i)
  change g.val c ∈ PrimalOrbit.orbit (fun i x => nearestData.reflect i x) [3,4,5] c
  rw [← nearestData.atOrbit_eq_words origin c _ inc]
  exact ⟨k,incident_eq origin ▸ hk,he⟩

theorem hullTransport (g : system.G) (P : Set Point) :
    g.val '' hull P = hull (g.val '' P) := by
  apply system.imageHull mirror_involutive _ g P
  exact fun i U => image_hull (mirrorPlacement_valid i) U

#print axioms nearestChamber
#print axioms nearestCorner
#print axioms nearestOriginPassive
#print axioms hullTransport
end Census.FourCap
