import RegisterUniversalDevelopment
import UniversalCoarseFaces

namespace Census.UniversalSite
open Geometry RegisterGauge RegisterMarks EndpointRegister

/-- The geometric inventory is counted over distinct extensional cells of
the indicated kind incident at an intrinsic model corner. -/
def HasInventory (X : Family) : Prop := ∀ x, site X x → ∀ k,
  Nonempty ({C : Cell // C∈X ∧ corner k C x} ≃ Fin (inventory k))

/-- Every global condition on the coarse family apart from its incidence
count follows from the flag development for this actual selector. -/
theorem eligible_iff_inventory {p : Problem} {e : Nat} (hp : p∈suppliedTables)
    (a : Accepted p e) {q : Fin p.n} (d : Develops hp a q) :
    Eligible (family hp a q) ↔ HasInventory (family hp a q) := by
  refine ⟨fun good => good.incidence,fun inc => ?_⟩
  exact {
    models := by rintro C ⟨u,rfl⟩; exact ⟨_,_,owner_copy hp a u⟩
    covers := covers hp a d
    faceToFace := fun _ m _ n different => face_to_face hp a d m n different
    locallyFinite := bounded hp a d
    incidence := inc
    vertexTransitive := by
      intro x hx y hy
      obtain ⟨g,coarse,_,hit⟩ := site_transitive hp a hx hy
      exact ⟨_,coarse,hit⟩ }

/-- A selected endpoint of any of the 35 supplied problems, based at any
state, develops to closed flags and actual compact coarse model cells.
The only remaining field of the specified tiling predicate is its exact
inventory at a site. -/
theorem solid_development_of_solution {p : Problem} (hp : p∈suppliedTables)
    {ids : List Nat} (good : ids∈fullSolutions p) :
    ∃ e, assembled p ids=some e ∧ ∃ a : Accepted p e, ∀ q : Fin p.n,
      Develops hp a q ∧ FaceToFace hp a q ∧
      (Eligible (family hp a q) ↔ HasInventory (family hp a q)) := by
  obtain ⟨e,eq,a,devel⟩ := flags_of_solution hp good
  exact ⟨e,eq,a,fun q => ⟨(devel q).1,(devel q).2,eligible_iff_inventory hp a (devel q).1⟩⟩

#print axioms eligible_iff_inventory
#print axioms solid_development_of_solution
end Census.UniversalSite
