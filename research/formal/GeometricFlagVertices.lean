import GeometricFacetCrossing
import GeometricEdgeRank
import Mathlib.Analysis.Convex.Between

namespace Census.Geometry.Recovery
open Set

/-- A uniquely maximizing point of a real affine functional. -/
def Peak (A : Cell) (x : Point) : Prop :=
  x ∈ A ∧ ∃ n : V, ∀ y ∈ A, y ≠ x → n.dot y.val < n.dot x.val

theorem Peak.transported {A : Cell} {x : Point} (h : Peak A x) (g : Motion) :
    Peak (g.toEquiv '' A) (g.toEquiv x) := by
  obtain ⟨mem,n,strict⟩ := h
  obtain ⟨m,b,weak,on⟩ := MetricHalfspace.affine_transport g n x
  refine ⟨mem_image_of_mem _ mem,m,?_⟩
  rintro _ ⟨y,hy,rfl⟩ neq
  have less := strict y hy (fun e => neq (congrArg g.toEquiv e))
  rw [(on x).mp rfl]
  exact lt_of_le_of_ne ((weak y).mp less.le) (fun eq => less.ne ((on y).mpr eq))

theorem Peak.restrict {A F : Cell} {x : Point} (h : Peak A x) (sub : F⊆A) (mem : x∈F) :
    Peak F x := ⟨mem,h.2.imp (fun _ hn y hy => hn y (sub hy))⟩

theorem seed_peak {k : Kind} {x : Point} (sx : seed k x) : Peak (solid k) x := by
  refine ⟨seedSolid sx,x.val,?_⟩
  intro y hy ne
  have a := (seedBounds k sx).1
  have b := (modelRadius k hy).1
  have sep : (x.val.x-y.val.x)^2+(x.val.y-y.val.y)^2+(x.val.z-y.val.z)^2 ≠ 0 := by
    rintro eq
    have ax : y.val.x=x.val.x := by nlinarith [sq_nonneg (x.val.y-y.val.y),sq_nonneg (x.val.z-y.val.z)]
    have ay : y.val.y=x.val.y := by nlinarith [sq_nonneg (x.val.x-y.val.x),sq_nonneg (x.val.z-y.val.z)]
    have az : y.val.z=x.val.z := by nlinarith [sq_nonneg (x.val.x-y.val.x),sq_nonneg (x.val.y-y.val.y)]
    exact ne (flat_inj (Prod.ext ax (Prod.ext ay az)))
  dsimp [V.dot] at a b ⊢
  have positive : 0 < (x.val.x-y.val.x)^2+(x.val.y-y.val.y)^2+(x.val.z-y.val.z)^2 :=
    lt_of_le_of_ne (by positivity) sep.symm
  nlinarith only [positive,a,b]

theorem corner_peak {A : Cell} {k : Kind} {x : Point} (cx : corner k A x) : Peak A x := by
  obtain ⟨g,copy,s,hs,rfl⟩ := cx
  rw [copy]
  exact (seed_peak hs).transported g

theorem Peak.not_between {A : Cell} {u x v : Point} (h : Peak A x)
    (hu : u∈A) (hv : v∈A) (ux : u≠x) (vx : v≠x) : ¬ Wbtw ℝ (flat u) (flat x) (flat v) := by
  intro on
  obtain ⟨_,n,st⟩ := h
  let L := dotMap n
  have p := (convex_halfSpace_lt L.isLinear (L (flat x))).segment_subset
    (show L (flat u)<L (flat x) from st u hu ux) (show L (flat v)<L (flat x) from st v hv vx) on.mem_segment
  exact lt_irrefl _ (show L (flat x)<L (flat x) from p)

def corners3 (x y z : Point) : Cell := {x,y,z}

theorem not_collinear_peaks {A : Cell} {x y z : Point} (a : Peak A x) (b : Peak A y) (c : Peak A z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) : ¬ Collinear ℝ (flat '' corners3 x y z) := by
  simp only [corners3,image_insert_eq,image_singleton]
  intro col
  rcases col.wbtw_or_wbtw_or_wbtw with h|h|h
  · exact b.not_between a.1 c.1 xy yz.symm h
  · exact c.not_between b.1 a.1 yz xz h
  · exact a.not_between c.1 b.1 xz.symm xy.symm h

theorem points_codim {A F S : Cell} (f : face A F) (inF : S ⊆ F)
    (nc : ¬ Collinear ℝ (flat '' S)) : codimensionOne S := by
  obtain ⟨_,proper,n,b,_,cut⟩ := f
  have nb : ∃ x ∈ A, n.dot x.val≠b := by
    by_contra! all
    apply proper
    rw [cut]; exact Subset.antisymm (fun _ h => h.1) (fun t ht => ⟨ht,all t ht⟩)
  obtain ⟨x,hx,diff⟩ := nb
  have bounds : chartSpan S ≤ plane (dotMap n) b := by
    apply affineSpan_le_of_subset_coe
    rintro _ ⟨t,ht,rfl⟩
    exact (in_plane ..).mpr ((show t∈{p | p∈A ∧ n.dot p.val=b} from cut ▸ inF ht).2)
  have nt : chartSpan S ≠ ⊤ := by
    intro top
    have all : flat x∈chartSpan S := by rw [top]; trivial
    exact diff ((in_plane ..).mp (bounds all))
  refine ⟨nt,?_⟩
  intro H large
  by_contra top
  have sn : (flat '' S).Nonempty := by
    by_contra! empty
    exact nc (by rw [empty]; exact collinear_empty ..)
  have n1 : ((chartSpan S : AffineSubspace ℝ Triple) : Set Triple).Nonempty :=
    sn.mono (fun _ h => mem_affineSpan ℝ h)
  have up := AffineSubspace.direction_lt_of_nonempty large n1
  have up' := AffineSubspace.direction_lt_of_nonempty (lt_top_iff_ne_top.mpr top) (n1.mono large.le)
  have aa := Submodule.finrank_lt_finrank_of_lt up
  have bb := Submodule.finrank_lt_finrank_of_lt up'
  have dim : Module.finrank ℝ Triple=3 := by simp [Triple,Module.finrank_prod]
  have topBound := Submodule.finrank_le (⊤ : AffineSubspace ℝ Triple).direction
  rw [dim] at topBound
  rw [direction_affineSpan] at aa
  rw [collinear_iff_finrank_le_one] at nc
  omega

#print axioms points_codim
end Census.Geometry.Recovery
