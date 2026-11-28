import OneCapPhysicalFaces
import KleinFlagPush

/-! The rank-three wall of each canonical flag is an actual supporting
plane of its marked model cell. Its inward orientation is preserved by
every valid placement in the developed flag tables. -/
namespace Census.OneCap.Coarse
open Projective Geometry KleinFlagSimplex Set
open OneCap.Physical

private def faceRow (q : Fin 56) : Z4 :=
  let n := normal q 2
  four n.1 n.2.1 n.2.2 0

private def inwardScale (q : Fin 56) := -SiteSolids.Setup.evalN (normal q 2) (corners q 3)

private theorem orientations (q : Fin 56) :
    0 < inwardScale q ∧ ∀ k, inwardScale q * adjoint q 3 k = -(factor q * faceRow q k) := by
  fin_cases q <;> decide +kernel

private theorem support_cast (q : Fin 56) (k : Fin 4) :
    ((faceRow q k : Int) : ℝ) = support q 2 k := by
  fin_cases k <;> simp [faceRow,support,Projective.four]

/-- The positive side of each rank-three barycentric facet contains the
entire corresponding tetrahedron, truncated tetrahedron or truncated octahedron. -/
theorem clip_owner (q : Fin 56) {x : Point} (hx : x ∈ markedCell q) : 0 ≤ (simplex q).side 3 x := by
  rw [markedCell,rootCell,SiteSolids.cellHull] at hx
  have bound := hx (support q 2) (fun _ hy => seed_support q 2 hy)
  have pos : 0 < (inwardScale q:ℝ) := by exact_mod_cast (orientations q).1
  have fac : 0 ≤ (factor q:ℝ) := by exact_mod_cast (validSimplex q).positive.le
  have rel (k : Fin 4) : (inwardScale q:ℝ) * (adjoint q 3 k:ℝ) = -(factor q * support q 2 k) := by
    rw [← support_cast]
    exact_mod_cast (orientations q).2 k
  have eq : (inwardScale q:ℝ) * (simplex q).side 3 x =
      -((factor q:ℝ) * linear (support q 2) (hom x.val)) := by
    change _ * (∑ k, (adjoint q 3 k:ℝ)*hom x.val k) = _
    simp only [linear,Finset.mul_sum,← mul_assoc,rel,neg_mul,Finset.sum_neg_distrib]
  apply nonneg_of_mul_nonneg_right _ pos
  rw [eq]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos fac bound)

private theorem mv_prod (A B : M4) (x : R4) (i : Fin 4) :
    mv (Projective.prod A B) x i = mv A (mv B x) i := by
  simp only [mv,Projective.prod,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]

/-- Exact sign transport for a developed simplex. The inverse placement's
positive time coordinate is the sole denominator of its pulled-back test. -/
theorem push_side_nonneg (F : Data) {P : Placement} (v : P.Valid) (r : Fin 4) (x : Point) :
    0 ≤ (F.push P).side r x ↔ 0 ≤ F.side r ((P.motion v).toEquiv.symm x) := by
  change 0 ≤ mv (Projective.prod F.adj P.backward) (hom x.val) r ↔
    0 ≤ mv F.adj (hom (act v.backwardSim x).val) r
  rw [mv_prod,act_hom]
  change 0 ≤ _ ↔ 0 ≤ linear (fun j => (F.adj r j:ℝ))
    (fun i => mv P.backward (hom x.val) i / mv P.backward (hom x.val) 3)
  rw [linear_scale]
  rw [le_div_iff₀ (time_pos v.backwardSim x),zero_mul]
  rfl

#print axioms clip_owner
#print axioms push_side_nonneg
end Census.OneCap.Coarse
