import OneCapComponentPacket
import OneCapOctants

/-! All 576 ordered pairs of actual flags in the 24-row tetrahedral
cell-center residue of endpoint zero. -/
namespace Census.OneCap.ResidueSample
open FlagStarArithmetic KleinFlagSimplex Projective
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def localNext (i : LocalRow) (r : Fin 4) : LocalRow :=
  Fin.ofNat _ ((ResidueData.nextRow (embed i) r).val - start)

private theorem embedsNext : ∀ (i : LocalRow) (r : Fin 4),
    embed (localNext i r) = ResidueData.nextRow (embed i) r := by decide +kernel

private theorem uniqueRows : ∀ i j : LocalRow, embed i = embed j → i=j := by decide +kernel
private theorem apex_common : ∀ i j : LocalRow, common i j 3 := by decide +kernel

def packetGeometry : ResidueGeo.Packet 0 3 LocalRow where
  embed := embed
  injective := fun {_ _} => uniqueRows _ _
  start := 0
  next := localNext
  edge := embedsNext
  coordinate := coordinate
  factor := factor
  positive i r := (columns i r).1
  columns i r := (columns i r).2.2
  sep := normal
  common := common
  tip := apex_common
  on i j r h := by
    have g := (pair_geometry i j).2.2 r
    rw [if_pos h] at g
    obtain ⟨same,eq⟩ := g
    exact ⟨funext same,eq⟩
  off i j r h := by simpa only [if_neg h] using (pair_geometry i j).2.2 r
  word := word
  path i j := (pair_geometry i j).1
  allowed i j := (pair_geometry i j).2.1
  cones := .octants SampleOctants.covers

/-- Every point in a geometric overlap lies in all facets traversed by the
witness path, including at the boundary of that overlap. -/
theorem intersectionOnPath (i j : LocalRow) (r : Fin 4) (hr : r ∈ word i j) {x : Geometry.Point}
    (hi : x ∈ (ResidueGeo.placed (embed i)).body) (hj : x ∈ (ResidueGeo.placed (embed j)).body) :
    x ∈ (ResidueGeo.placed (embed i)).panel r :=
  (packetGeometry.component.forced i j r hr).forces hi hj

#print axioms intersectionOnPath
end Census.OneCap.ResidueSample
