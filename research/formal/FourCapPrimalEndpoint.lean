import FourCapTiling
import FourCapChamberBisector
import FourCapPrimalEdges

/-! Actual rank-zero symmetries. A bisector reflection fixes the center of
every empty sphere through its two sites, hence fixes each incident cell as
a set. The statement quantifies over the infinite developed family. -/
namespace Census.FourCap
open Geometry Projective FourCapPrimal Set

theorem physicalEdgeReflection (a : Fin 30) : ∃ g : system.G,
    maps (frame g) family family ∧
    g.val origin = neighbor a ∧ g.val (neighbor a) = origin ∧
    ∀ A ∈ family, origin ∈ A → neighbor a ∈ A → g.val '' A = A := by
  obtain ⟨w,j,h0,hn⟩ := allNeighbors a
  let p := frameWord (w.map passive)
  let s := generator (active j)
  have p0 : p.val origin = origin := (frameWord_apply _ _).trans h0
  have pn : p.val (s.val origin) = neighbor a := (frameWord_apply _ _).trans hn
  let g := p*s*p⁻¹
  have app (x : Point) : g.val x = p.val (s.val (p.val.symm x)) := rfl
  have pinv : p.val.symm origin = origin := p.val.symm_apply_eq.mpr p0.symm
  have before : p.val.symm (neighbor a) = s.val origin := p.val.symm_apply_eq.mpr pn.symm
  have go : g.val origin = neighbor a := by rw [app,pinv,pn]
  have gn : g.val (neighbor a) = origin := by
    rw [app,before]
    exact (congrArg p.val (mirror_involutive (active j) origin)).trans p0
  refine ⟨g,family_maps g,go,gn,?_⟩
  rintro A ⟨v,b,rfl⟩ ho he
  let z := circumsphere v b
  let c := v.val (cornerPoint (baseCorner b))
  have fromOrigin : origin ∈ nearest c :=
    (z.site_mem_tile_iff (nearestFinite _) originSite).mp ((sphere_tile v b).symm ▸ ho)
  have fromEdge : neighbor a ∈ nearest c :=
    (z.site_mem_tile_iff (nearestFinite _) ⟨g,go⟩).mp ((sphere_tile v b).symm ▸ he)
  have eq : coshSq c origin = coshSq c (neighbor a) :=
    le_antisymm (fromOrigin.2 _ fromEdge.1) (fromEdge.2 _ fromOrigin.1)
  have dist : coshSq (p.val.symm c) origin = coshSq (p.val.symm c) (s.val origin) := by
    have left := system.metric p (p.val.symm c) origin
    have right := system.metric p (p.val.symm c) (s.val origin)
    rw [p.val.apply_symm_apply,p0] at left
    rw [p.val.apply_symm_apply,pn] at right
    exact left.symm.trans (eq.trans right)
  have fix : g.val c = c := by
    rw [app]
    have hs := mirror_bisector_fix (active j) (p.val.symm c) j.isLt dist
    change s.val (p.val.symm c) = p.val.symm c at hs
    rw [hs,p.val.apply_symm_apply]
  change g.val '' translate v b = translate v b
  have tile : translate v b = hull (nearest c) := baseTranslated v b
  rw [tile,hullTransport,nearestTransport,fix]

#print axioms physicalEdgeReflection
end Census.FourCap
