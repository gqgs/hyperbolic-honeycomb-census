import SolidMetric
import Mathlib.Topology.Compactness.Compact

namespace Census.Geometry
open Set

theorem corner_transport {k c x} {g : Motion} (h : corner k c x) :
    corner k (g.toEquiv '' c) (g.toEquiv x) := by
  obtain ⟨s,hs,y,hy,hx⟩ := h
  refine ⟨s.then g,?_,y,hy,congrArg g.toEquiv hx⟩
  change g.toEquiv '' c = _
  rw [hs]
  simp [Motion.then,Set.image_image]

theorem cellHasCorner (X : Tiling) {c : Cell} (hc : c ∈ X.val) :
    ∃ k x, corner k c x := by
  obtain ⟨k,g,hg⟩ := X.property.models c hc
  have hex : (sites k).length > 0 := by cases k <;> decide
  have hm : (sites k)[0] ∈ sites k := List.getElem_mem hex
  let p := placedSite k (sites k)[0] hm
  exact ⟨k,g.toEquiv p,g,hg,p,⟨_,hm,rfl⟩,rfl⟩

def cellsAt (X : Tiling) (o : Point) (k : Kind) : Set Cell :=
  {c | c ∈ X.val ∧ corner k c o}
def starAt (X : Tiling) (o : Point) : Set Point :=
  ⋃ c ∈ cellsAt X o .tetra ∪ cellsAt X o .truncatedTetra ∪ cellsAt X o .truncatedOcta, c

theorem cellsAtFinite (X : Tiling) {o : Point} (ho : site X.val o) (k : Kind) :
    (cellsAt X o k).Finite := by
  obtain ⟨e⟩ := X.property.incidence o ho k
  haveI : Finite (cellsAt X o k) := Finite.of_injective e e.injective
  exact Set.toFinite _

theorem rootStarHitsEveryOrbit (X : Tiling) {o : Point} (ho : site X.val o) (x : Point) :
    ∃ g : Motion, maps g X.val X.val ∧ g.toEquiv x ∈ starAt X o := by
  obtain ⟨c,hc,hx⟩ := X.property.covers x
  obtain ⟨k,y,hy⟩ := cellHasCorner X hc
  obtain ⟨g,gm,go⟩ := X.property.vertexTransitive y ⟨c,hc,k,hy⟩ o ho
  have has : g.toEquiv '' c ∈ cellsAt X o k := ⟨(gm _).mp hc,go ▸ corner_transport hy⟩
  refine ⟨g,gm,Set.mem_iUnion.mpr ⟨g.toEquiv '' c,Set.mem_iUnion.mpr ⟨?_,⟨x,hx,rfl⟩⟩⟩⟩
  cases k <;> simp_all only [Set.mem_union,or_true,true_or]

/-- Compactness of the actual cells in the chosen geometric topology is the
remaining input. Vertex transitivity and the prescribed finite incidence then
give a compact set meeting every full-symmetry orbit. -/
theorem compactFundamentalStar [TopologicalSpace Point] (X : Tiling) {o : Point}
    (ho : site X.val o) (compact : ∀ c ∈ X.val, IsCompact c) :
    IsCompact (starAt X o) ∧
      ∀ x, ∃ g : Motion, maps g X.val X.val ∧ g.toEquiv x ∈ starAt X o := by
  refine ⟨?_,rootStarHitsEveryOrbit X ho⟩
  have finite := ((cellsAtFinite X ho .tetra).union (cellsAtFinite X ho .truncatedTetra)).union
    (cellsAtFinite X ho .truncatedOcta)
  apply finite.isCompact_biUnion
  intro c hc
  rcases hc with (ht|hu)|hv
  · exact compact c ht.1
  · exact compact c hu.1
  · exact compact c hv.1

#print axioms rootStarHitsEveryOrbit
#print axioms compactFundamentalStar
end Census.Geometry
