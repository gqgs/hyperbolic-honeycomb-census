import UniversalPhysicalFlags
import GeometricMotionOrientation

/-! The 32 normalized rank transitions use the actual ordered site/neighbor
quadruples. All integer representatives are future-pointing. -/
namespace Census.UniversalSite.FlagSign
open Geometry Projective PrimalOrbit RegisterGauge
open Geometry.Orientation
open Matrix

def columns (t : Fin 7) : M4 := Fin.cases (four 0 0 0 1) (neighborColumn t)
def across (k : Fin 32) (i : Fin 4) : Z4 := imv (matrixAt k) (columns (target k) i)
def det3 (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
  - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
  + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0
def det4 (A : M4) : ℤ :=
  ∑ j : Fin 4, (-1)^(j.val)*A 0 j*det3 ((Matrix.of A).submatrix Fin.succ j.succAbove)

theorem det4_eq (A : M4) : det4 A=(Matrix.of A).det := by
  rw [Matrix.det_succ_row_zero]
  exact Finset.sum_congr rfl (fun j _ => congrArg _ (Matrix.det_fin_three _).symm)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem certificate (k : Fin 32) : det4 (columns (source k))*det4 (across k)<0 ∧
    ∀ i, 0 < across k i 3 := by fin_cases k <;> decide +kernel

noncomputable def localQuad (t : Fin 7) : Quad := Fin.cases origin (localNeighbor t)

theorem local_rep (t : Fin 7) (i : Fin 4) : Represents (localQuad t i) (columns t i) := by
  refine Fin.cases ?_ (neighbor_represents t) i
  constructor
  · change (0 : Int)<1
    decide
  · intro j
    fin_cases j <;> first | (change (0:ℝ)=((0:Int):ℝ)/((1:Int):ℝ); norm_num) | (change (1:ℝ)=((1:Int):ℝ)/((1:Int):ℝ); norm_num)

theorem across_rep (k : Fin 32) (i : Fin 4) :
    Represents ((isometry k).val (localQuad (target k) i)) (across k i) :=
  represents_act (sim k) (local_rep _ _) ⟨(certificate k).2 i,fun _ => rfl⟩

/-- Recover the integer determinant up to an explicitly positive rescaling
from all four future homogeneous representatives. -/
theorem volume_scale (p : Quad) (A : M4) (rep : ∀ i, Represents (p i) (A i)) :
    volume p=(∏ i : Fin 4,(A i 3 : ℝ)⁻¹) * (det4 A : ℝ) := by
  let B := (Matrix.of A).map (fun z : Int => (z : ℝ))
  have eq : homogeneous p=Matrix.of (fun i j => ((A i 3 : ℝ)⁻¹)*B i j) := by
    ext i j
    have c : coord (p i) j=Projective.hom (p i).val j := by fin_cases j <;> rfl
    change coord (p i) j= ((A i 3 : ℝ)⁻¹)*(A i j : ℝ)
    rw [c,(rep i).2,div_eq_mul_inv,mul_comm]
  rw [volume,eq,Matrix.det_mul_column,det4_eq,Int.cast_det]

theorem local_product (k : Fin 32) :
    normVolume (localQuad (source k)) * normVolume ((isometry k).val ∘ localQuad (target k)) < 0 := by
  let X := columns (source k)
  let Y := across k
  let s := localQuad (source k)
  let t := (isometry k).val ∘ localQuad (target k)
  have rs : ∀ i, Represents (s i) (X i) := local_rep _
  have rt : ∀ i, Represents (t i) (Y i) := across_rep _
  have fac (v : Quad) : 0 < ∏ i, (radius (v i))⁻¹ := Finset.prod_pos (fun _ _ => inv_pos.mpr (radius_pos _))
  have pos {v : Quad} {A : M4} (rep : ∀ i, Represents (v i) (A i)) : 0 < ∏ i, (A i 3 : ℝ)⁻¹ :=
    Finset.prod_pos (fun i _ => inv_pos.mpr (by exact_mod_cast (rep i).1))
  have h : (det4 X : ℝ) * (det4 Y : ℝ) < 0 := by exact_mod_cast (certificate k).1
  change normVolume s * normVolume t < 0
  rw [normVolume_eq,normVolume_eq,volume_scale s X rs,volume_scale t Y rt]
  have p := mul_pos (mul_pos (fac s) (pos rs)) (mul_pos (fac t) (pos rt))
  exact (show _ = _ by ring).trans_lt (mul_neg_of_pos_of_neg p h)

#print axioms certificate
#print axioms local_product
end Census.UniversalSite.FlagSign
