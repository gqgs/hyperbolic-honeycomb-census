import GeometricVertexFanSectors

/-! Exact generators of every actual wedge, in the common orthogonal
tangent plane to the round unit sphere. Interior uses the two strictly
positive coefficients. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Set Orientation
variable {X : Tiling} {o : Point}

private noncomputable def innerAt (o : Point) (a : Triple) : Triple →ₗ[ℝ] ℝ :=
  (dotL (roundMap o a)).comp (roundMap o)

noncomputable def projection (o : Point) (a : Triple) : Triple →ₗ[ℝ] Triple :=
  LinearMap.id - (innerAt o a).smulRight a

theorem projection_apply (o : Point) (a d : Triple) :
    projection o a d = d-form o a d • a := by
  change d-dot (roundMap o a) (roundMap o d) • a=_
  rw [round_inner]

theorem basis_unit (s : Node X o) (j : Fin 3) : form o (basis s j) (basis s j)=1 :=
  (edgePoint (flag s).val j).property |> (fun h => by simpa only [basis,edgeBasis_apply] using h)

theorem projection_tip (s : Node X o) (j : Fin 3) : projection o (basis s j) (basis s j)=0 := by
  rw [projection_apply,basis_unit,one_smul,sub_self]

theorem projection_coord (s : Node X o) {j k : Fin 3} (ne : k≠j) (v : Triple) :
    (basis s).coord k (projection o (basis s j) v)=(basis s).coord k v := by
  rw [projection_apply,map_sub,map_smul]
  change _-_*((basis s).repr (basis s j) k)=_
  rw [Module.Basis.repr_self_apply,if_neg ne.symm,mul_zero,sub_zero]

/-- Positive and closed wedges are treated by the same generators. -/
def coeffOK (strict : Bool) (z : ℝ) : Prop := if strict then 0<z else 0≤z

def generated (strict : Bool) (s : Node X o) (j : Fin 3) : Set Triple :=
  {v | ∃ c : Fin 3 → ℝ, (∀ k, k≠j → coeffOK strict (c k)) ∧
    ∑ k, c k • (roundMap o) (projection o (basis s j) (basis s k))=v}

theorem generated_iff (strict : Bool) (s : Node X o) (j : Fin 3) (v : Triple)
    (perp : form o (basis s j) v=0) :
    roundMap o v ∈ generated strict s j ↔ ∀ k, k≠j → coeffOK strict ((basis s).coord k v) := by
  let L := (roundMap o).comp (projection o (basis s j))
  have fixp : projection o (basis s j) v=v := by rw [projection_apply,perp,zero_smul,sub_zero]
  have eqv : L v=roundMap o v := by change roundMap o (projection o (basis s j) v)=_; rw [fixp]
  constructor
  · rintro ⟨c,hc,eq⟩ k kj
    let d := ∑ n, c n • (basis s n)
    have rel : projection o (basis s j) d=v := by
      apply (roundEquiv o).injective
      change L d=roundMap o v
      simpa only [d,map_sum,map_smul,L,LinearMap.comp_apply] using eq
    rw [←rel,projection_coord s kj]
    have cd : (basis s).coord k d=c k := by
      change (basis s).repr (∑ n, c n • basis s n) k=c k
      rw [(basis s).repr_sum_self]
    rw [cd]; exact hc k kj
  · intro h
    refine ⟨fun k => (basis s).coord k v,h,?_⟩
    change ∑ k, ((basis s).repr v k) • L (basis s k)=roundMap o v
    simp_rw [←map_smul L]
    rw [←map_sum, (basis s).sum_repr]
    exact eqv

/-- These are the very same projected vectors used to compute the five
Gaussian wedge shapes, up to one common positive factor. -/
theorem projected_native (s : Node X o) (i j : Fin 3) :
    projectTangent (xyz3 (flag s).val i) (xyz3 (flag s).val j) =
      (27:ℝ) • (roundMap o (projection o (basis s i) (basis s j))) := by
  have e (k : Fin 3) : xyz3 (flag s).val k = (3:ℝ) • roundMap o (basis s k) := by
    unfold xyz3; rw [basis,edgeBasis_apply]; rfl
  have dd (x y : Triple) : dot ((3:ℝ) • x) ((3:ℝ) • y)=9*dot x y := by simp [dot]; ring
  rw [projectTangent,e,e,dd,round_inner,projection_apply,map_sub,map_smul,smul_sub,smul_smul,
    smul_smul,smul_smul]
  ring_nf

/-- Orthogonally projected wedges from the actual incident cells fill the
whole round tangent plane. -/
theorem plane_cover (s : Node X o) (i : Fin 3) (w : Triple) (perp : dot (roundMap o (basis s i)) w=0) :
    ∃ (t : Node X o) (j : Fin 3), basis t j=basis s i ∧ w∈generated false t j := by
  let v := (roundEquiv o).symm w
  have eq : roundMap o v=w := (roundEquiv o).apply_symm_apply w
  obtain ⟨t,j,atTip,contains⟩ := sector_cover s i v
  have hp : form o (basis t j) v=0 := by rw [←round_inner,eq,atTip,perp]
  exact ⟨t,j,atTip,eq ▸ (generated_iff false t j v hp).mpr contains⟩

theorem plane_interiors {s t : Node X o} {i j : Fin 3} (ne : s≠t) (same : basis t j=basis s i)
    {w : Triple} (perp : dot (roundMap o (basis s i)) w=0)
    (left : w∈generated true s i) (right : w∈generated true t j) : False := by
  let v := (roundEquiv o).symm w
  have eq : roundMap o v=w := (roundEquiv o).apply_symm_apply w
  have hp : form o (basis s i) v=0 := by rw [←round_inner,eq,perp]
  exact Set.disjoint_left.mp (sector_disjoint ne same)
    ((generated_iff true s i v hp).mp (eq.symm ▸ left))
    ((generated_iff true t j v (same.symm ▸ hp)).mp (eq.symm ▸ right))

#print axioms projected_native
#print axioms plane_cover
#print axioms plane_interiors
end Census.Geometry.Recovery.SiteSphere.VertexFan
