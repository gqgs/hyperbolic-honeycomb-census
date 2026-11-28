import UniversalPhysicalFlags
import GeometricFacetRank

/-! The physical edge selections of a rank-three crossing agree on both
sides. Their three common vertices select the shared maximal exposed face
intrinsically and determine the opposite cell. -/
namespace Census.UniversalSite
open Geometry Projective PrimalOrbit SiteSolids RegisterGauge RegisterMarks EndpointRegister Recovery Set

private theorem check3 : ∀ k : Fin 32, direction k=3 → ∀ i : Fin 3, i≠2 →
    samePlace (imv (matrixAt k) (neighborColumn (target k) i)) (neighborColumn (source k) i) :=
  by decide +kernel

private theorem outer_distinct {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)
    {q : Fin p.n} (d : Develops hp a q) (u : (system hp a).Lift q) :
    owner hp a ((system hp a).rank q 3 u) ≠ owner hp a u := by
  intro eq
  have equiv := (owner_iff_center hp a d _ _).mp eq
  have pt : ((system hp a).shift 3 u.val.1).val (point (stateType (a.rank 3 u.val.1)) 3) =
      point (stateType u.val.1) 3 := u.val.2.val.injective equiv
  have strict := opposite_corner hp a 3 u.val.1
  rw [pt] at strict
  exact (not_lt_of_ge (((proto _).point_mem (validProto _) 3) 3)) strict

private theorem point_mem {k : Kind} {C : Cell} {x : Point} (h : corner k C x) : x∈C := by
  obtain ⟨g,rfl,y,hy,rfl⟩ := h
  exact ⟨_,seedSolid hy,rfl⟩

theorem physicalFlag_three {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)
    {q : Fin p.n} (d : Develops hp a q) (eligible : Eligible (family hp a q)) (u : (system hp a).Lift q) :
    physicalFlag hp a ((system hp a).rank q 3 u) =
      FacetRank.next (X:=⟨family hp a q,eligible⟩) (physicalFlag hp a u) := by
  let X : Tiling := ⟨family hp a q,eligible⟩
  let f : Geometry.Flag X.val := physicalFlag hp a u
  let v := (system hp a).rank q 3 u
  let h : Geometry.Flag X.val := physicalFlag hp a v
  have siteEq : h.x=f.x := by
    exact (physicalFlag_site hp a v).trans (((ranked hp a).held_corner u [3] 0 (by decide)).trans
      (physicalFlag_site hp a u).symm)
  have neighbors (i : Fin 3) (hi : i≠2) : h.neighbor i = f.neighbor i := by
    let k := key a 3 u.val.1
    obtain ⟨s,r,t⟩ := allowed hp a 3 u.val.1
    change source k = stateType u.val.1 at s
    change direction k = 3 at r
    change target k = stateType (a.rank 3 u.val.1) at t
    apply congrArg u.val.2.val
    change (isometry k).val (localNeighbor (stateType (a.rank 3 u.val.1)) i) = localNeighbor (stateType u.val.1) i
    rw [←s,←t]
    exact represents_unique (represents_act (sim k) (neighbor_represents _ _) (check3 k r i hi)) (neighbor_represents _ _)
  have ne : h.cell≠f.cell := outer_distinct hp a d u
  have common : flagTriple f ⊆ f.cell ∩ h.cell := by
    intro z hz
    rcases hz with hz|hz|hz
    · subst z
      exact ⟨point_mem (Edge.flag_corner f),siteEq ▸ point_mem (Edge.flag_corner h)⟩
    · subst z
      exact ⟨point_mem (Edge.edge_corner f 0),neighbors 0 (by decide) ▸ point_mem (Edge.edge_corner h 0)⟩
    · change z = f.neighbor 1 at hz
      subst z
      exact ⟨point_mem (Edge.edge_corner f 1),neighbors 1 (by decide) ▸ point_mem (Edge.edge_corner h 1)⟩
  have real := eligible.faceToFace _ f.memberX _ h.memberX ne.symm
  have nonempty : (f.cell ∩ h.cell).Nonempty := ⟨f.x,common (by simp [flagTriple,corners3])⟩
  obtain ⟨fa,fb⟩ := real.resolve_left nonempty.ne_empty
  have facet := selected_unique fa common
  let inc : FacetIncidence X := Flag.incidence f
  have adjacent : inc.Adjacent h.cell := ⟨h.memberX,ne,facet,by change face h.cell (flagFacet f); rwa [←facet]⟩
  have uniq := unique_facet_neighbor X inc.member inc.exposed inc.codim
  apply FacetRank.deterministic _ (FacetRank.step (X:=X) f)
  exact ⟨uniq.unique adjacent inc.incident,siteEq,neighbors 0 (by decide),neighbors 1 (by decide)⟩

#print axioms physicalFlag_three
end Census.UniversalSite
