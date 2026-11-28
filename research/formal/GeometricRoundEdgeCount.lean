import GeometricSiteEdgeCount
import GeometricSiteContinuation

namespace Census.Geometry.Recovery.SiteSphere
open Machine Set Orientation
variable {X : Tiling} {o : Point}

noncomputable def direction (o y : Point) : Triple := (3:ℝ) • roundEquiv o (edgeDir o y)
def RoundEdges (X : Tiling) (o : Point) := Set.range (fun u : AtSite X.val o => direction o '' ends u)

theorem direction_injective (o : Point) : Set.InjOn (direction o) {y | coshSq o y=64} := by
  intro y hy z hz eq
  have eight {p : Point} (hp : coshSq o p=64) : pairing o p=8 := by
    have h := (pairing_sq o p).trans hp
    have pos := div_pos (ChamberNearest.Klein.mixedPositive o p) (mul_pos (radius_pos o) (radius_pos p))
    change 0<pairing o p at pos
    nlinarith only [h,pos]
  have P := edge_pair o y z
  have Q := edge_pair o y y
  have d : edgeDir o y=edgeDir o z := (roundEquiv o).injective ((smul_right_inj (by norm_num : (3:ℝ)≠0)).mp eq)
  rw [←d,eight hy,eight hz] at P
  rw [eight hy] at Q
  have self := (pairing_sq y y).trans (selfCosh y)
  have sign := div_pos (ChamberNearest.Klein.mixedPositive y y) (mul_pos (radius_pos y) (radius_pos y))
  change 0<pairing y y at sign
  have one : pairing y z=1 := by nlinarith only [P,Q,self,sign]
  have dist := (pairing_sq y z).symm
  rw [one,one_pow] at dist
  have h := coordinateBound y z
  rw [dist] at h
  have t : (y.val.x-z.val.x)^2≤0 ∧ (y.val.y-z.val.y)^2≤0 ∧ (y.val.z-z.val.z)^2≤0 := by
    constructor
    · linarith only [h,sq_nonneg (y.val.y-z.val.y),sq_nonneg (y.val.z-z.val.z)]
    constructor
    · linarith only [h,sq_nonneg (y.val.x-z.val.x),sq_nonneg (y.val.z-z.val.z)]
    · linarith only [h,sq_nonneg (y.val.x-z.val.x),sq_nonneg (y.val.y-z.val.y)]
  have zero {x : ℝ} (h : x^2≤0) : x=0 := by nlinarith only [h,sq_nonneg x]
  apply flat_inj
  refine Prod.ext (sub_eq_zero.mp (zero t.1)) (Prod.ext ?_ ?_)
  · exact sub_eq_zero.mp (zero t.2.1)
  · exact sub_eq_zero.mp (zero t.2.2)

noncomputable def geometricEdges : EdgeSet X o ≃ RoundEdges X o := by
  let f (s : EdgeSet X o) : RoundEdges X o := ⟨direction o '' s.val,by
    obtain ⟨u,h⟩ := s.property
    exact ⟨u,congrArg _ h⟩⟩
  apply Equiv.ofBijective f
  have inShell (s : EdgeSet X o) {y} (h : y∈s.val) : coshSq o y=64 := by
    obtain ⟨u,eq⟩ := s.property
    rw [←eq] at h
    rcases h with h|h
    · exact u.property ▸ h ▸ u.val.edges 0
    · exact u.property ▸ h ▸ u.val.edges 1
  constructor
  · intro s t h
    have eq : direction o '' s.val=direction o '' t.val := congrArg Subtype.val h
    apply Subtype.ext
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨z,hz,img⟩ := eq ▸ mem_image_of_mem (direction o) hy
      exact direction_injective o (inShell t hz) (inShell s hy) img ▸ hz
    · intro z hz
      obtain ⟨y,hy,img⟩ := eq.symm ▸ mem_image_of_mem (direction o) hz
      exact direction_injective o (inShell s hy) (inShell t hz) img ▸ hy
  · intro ⟨s,sh⟩
    obtain ⟨u,eq⟩ := sh
    exact ⟨edgeKey u,Subtype.ext eq⟩

theorem round_edges_count (ho : site X.val o) : Nat.card (RoundEdges X o)=84 :=
  (Nat.card_congr geometricEdges.symm).trans (edges_count ho)

#print axioms round_edges_count
end Census.Geometry.Recovery.SiteSphere
