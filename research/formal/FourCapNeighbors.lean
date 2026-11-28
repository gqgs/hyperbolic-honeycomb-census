import FourCapNeighborKeys
import FourCapTiling

/-! The nearest corner directions of a common root cell are intrinsic to
the actual tiling. In particular every ambient symmetry fixing the root acts
on the displayed thirty neighbors, irrespective of its source or determinant. -/
namespace Census.FourCap
open Set Geometry FourCapPrimal SiteSolids

def edgeNeighbor (p : Point) : Prop := coshSq origin p = 64 ∧
  ∃ A ∈ family, origin ∈ A ∧ ∃ k, corner k A p

theorem edgeNeighbor_iff (p : Point) : edgeNeighbor p ↔ p ∈ range neighbor := by
  constructor
  · rintro ⟨d,A,ha,ho,k,hk⟩
    obtain ⟨f,rfl⟩ := root_cells A ha ho
    have inside := ((intrinsicCorners (actualModel f) k p).mp hk).2
    rw [← actualSeeds] at inside
    obtain ⟨j,eq⟩ := edge_in_cell inside d
    exact ⟨rayId f j,eq.symm⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨f,j,e⟩ := rayOccurs a
    obtain ⟨_,ho⟩ := (star_at_origin (actualCell f)).mpr ⟨f,rfl⟩
    refine ⟨neighbor_metric a,actualCell f,actual_mem f,ho,setup5.kind f,?_⟩
    apply (intrinsicCorners (actualModel f) _ _).mpr
    rw [← actualSeeds,← e]
    exact ⟨rfl,seedNeighbor f j⟩

theorem edgeNeighbor_map (g : Motion) (hg : maps g family family)
    (fixes : g.toEquiv origin = origin) {p : Point} (hp : edgeNeighbor p) :
    edgeNeighbor (g.toEquiv p) := by
  obtain ⟨d,A,ha,ho,k,hk⟩ := hp
  refine ⟨?_,g.toEquiv '' A,(hg A).mp ha,⟨origin,ho,fixes⟩,k,corner_transport hk⟩
  simpa only [fixes] using (g.metric origin p).trans d

theorem neighborPermutation (g : Motion) (hg : maps g family family)
    (fixes : g.toEquiv origin = origin) : ∃ σ : Equiv.Perm (Fin 30),
    ∀ a, g.toEquiv (neighbor a) = neighbor (σ a) := by
  classical
  have move (a : Fin 30) : g.toEquiv (neighbor a) ∈ range neighbor :=
    (edgeNeighbor_iff _).mp (edgeNeighbor_map g hg fixes ((edgeNeighbor_iff _).mpr (mem_range_self a)))
  let image := fun a => (move a).choose
  have images (a) : neighbor (image a) = g.toEquiv (neighbor a) := (move a).choose_spec
  have inj : Function.Injective image := by
    intro a b h
    exact neighbor_injective (g.toEquiv.injective ((images a).symm.trans
      ((congrArg neighbor h).trans (images b))))
  exact ⟨Equiv.ofBijective image ⟨inj,Finite.surjective_of_injective inj⟩,fun a => (images a).symm⟩

#print axioms edgeNeighbor_iff
#print axioms neighborPermutation
end Census.FourCap
