import UniversalSiteAssembly
import OneCapCoarseSites

/-! The model-corner definition of a coarse site agrees exactly with the
developed rank-zero points. All actual return motions preserve the coarse
family as well as the flag family. -/
namespace Census.UniversalSite
open Geometry Set RegisterGauge EndpointRegister EndpointContinuation FlagDevelopment.Models SiteSolids
variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}

def family (q : Fin p.n) : Family := range (owner hp a (q:=q))

theorem root_corner (u : (system hp a).Lift q) :
    (ranked hp a).corner u 0 = u.val.2.val origin := by
  change u.val.2.val (OneCap.vertex _ 0) = _
  rw [OneCap.Physical.root_vertex]

theorem site_iff (x : Point) :
    site (family hp a q) x ↔ ∃ u : (system hp a).Lift q, (ranked hp a).corner u 0=x := by
  constructor
  · rintro ⟨_,⟨u,rfl⟩,k,g,copy,y,hy,rfl⟩
    have inside : g.toEquiv y ∈ owner hp a u := copy ▸ ⟨y,seedSolid hy,rfl⟩
    obtain ⟨w,internal,mem⟩ := assemble_owner hp a u inside
    let v := finish u w
    have other : corner k (owner hp a v) (g.toEquiv y) := (hold_word hp a u w internal).symm ▸ ⟨g,copy,y,hy,rfl⟩
    obtain ⟨_,z,seed,hit⟩ := (intrinsicCorners (owner_copy hp a v) k (g.toEquiv y)).mp other
    obtain ⟨s,hs,eq⟩ := mem
    let t := representative (stateType v.val.1)
    have same : s=(motion OneCap.Physical.physical (OneCap.Physical.owner t)).toEquiv z :=
      v.val.2.val.injective (eq.trans hit.symm)
    have zero := OneCap.Coarse.only_site t hs (same.symm ▸ ⟨z,seed,rfl⟩)
    exact ⟨v,(root_corner hp a v).trans (zero ▸ eq)⟩
  · rintro ⟨u,rfl⟩
    let t := representative (stateType u.val.1)
    obtain ⟨y,seed,go⟩ := seed_zero OneCap.Physical.physical (OneCap.Physical.owner t)
    refine ⟨owner hp a u,⟨u,rfl⟩,OneCap.Physical.kind t,placement hp a u,owner_copy hp a u,y,seed,?_⟩
    rw [root_corner]
    exact congrArg u.val.2.val go

theorem move_owner (g : (system hp a).returns q) (u : (system hp a).Lift q) :
    owner hp a ((system hp a).reindex q g u) = ((models hp a).motion g.val).toEquiv '' owner hp a u := by
  change (g.val*u.val.2).val '' _ = g.val.val '' (u.val.2.val '' _)
  rw [image_image]; rfl

theorem owner_maps (g : (system hp a).returns q) :
    maps ((models hp a).motion g.val) (family hp a q) (family hp a q) := by
  intro C
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,move_owner hp a g u⟩
  · rintro ⟨v,h⟩
    obtain ⟨u,rfl⟩ := ((system hp a).reindex q g).surjective v
    exact ⟨u,Set.image_injective.mpr g.val.val.injective ((move_owner hp a g u).symm.trans h)⟩

theorem site_transitive {x y : Point} (hx : site (family hp a q) x) (hy : site (family hp a q) y) :
    ∃ g : (system hp a).returns q,
      maps ((models hp a).motion g.val) (family hp a q) (family hp a q) ∧
      maps ((models hp a).motion g.val) (flags hp a q) (flags hp a q) ∧
      ((models hp a).motion g.val).toEquiv x=y := by
  obtain ⟨u,rfl⟩ := (site_iff hp a x).mp hx
  obtain ⟨v,rfl⟩ := (site_iff hp a y).mp hy
  obtain ⟨g,flag,eq⟩ := transitive hp a u v
  exact ⟨g,owner_maps hp a g,flag,eq⟩

#print axioms site_iff
#print axioms site_transitive
end Census.UniversalSite
