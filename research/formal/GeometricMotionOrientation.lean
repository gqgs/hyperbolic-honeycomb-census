import ChamberNearestKlein
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Orientation character of an arbitrary metric motion of the Klein ball.
Compare two ordered frames by the determinant of their mixed Lorentz Gram
matrix. No projective matrix for the motion is supplied. -/
namespace Census.Geometry.Orientation
open Matrix
open scoped Matrix
set_option maxHeartbeats 1200000

noncomputable def radius (x : Point) : ℝ := Real.sqrt (1-7*x.val.dot x.val)
theorem radius_pos (x : Point) : 0<radius x := Real.sqrt_pos.mpr (sub_pos.mpr x.property)
theorem radius_sq (x : Point) : radius x ^ 2=1-7*x.val.dot x.val :=
  Real.sq_sqrt (sub_pos.mpr x.property).le

noncomputable def pairing (x y : Point) : ℝ :=
  (1-7*x.val.dot y.val)/(radius x*radius y)

theorem pairing_sq (x y : Point) : pairing x y ^ 2 = coshSq x y := by
  rw [pairing,div_pow,mul_pow,radius_sq,radius_sq,coshSq]

theorem pairing_motion (g : Motion) (x y : Point) :
    pairing (g.toEquiv x) (g.toEquiv y)=pairing x y := by
  have pos (a b : Point) : 0 < pairing a b :=
    div_pos (ChamberNearest.Klein.mixedPositive a b) (mul_pos (radius_pos a) (radius_pos b))
  apply (sq_eq_sq₀ (pos _ _).le (pos _ _).le).mp
  rw [pairing_sq,pairing_sq,g.metric]

abbrev Quad := Fin 4 → Point
def coord (p : Point) : Fin 4 → ℝ := ![p.val.x,p.val.y,p.val.z,1]
noncomputable def homogeneous (p : Quad) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => coord (p i) j
noncomputable def lifted (p : Quad) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (radius (p i))⁻¹ * coord (p i) j
noncomputable def lorentz : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-7,-7,-7,1]

/-- Ordered affine orientation in the Klein coordinates, using homogeneous rows. -/
noncomputable def volume (p : Quad) := (homogeneous p).det
noncomputable def normVolume (p : Quad) := (lifted p).det

theorem normVolume_eq (p : Quad) :
    normVolume p = (∏ i, (radius (p i))⁻¹) * volume p := by
  exact Matrix.det_mul_column (fun i => (radius (p i))⁻¹) (homogeneous p)

theorem normVolume_pos (p : Quad) : 0 < normVolume p ↔ 0 < volume p := by
  rw [normVolume_eq]
  exact mul_pos_iff_of_pos_left (Finset.prod_pos (fun i _ => inv_pos.mpr (radius_pos (p i))))

private theorem gram_apply (p q : Quad) (i j : Fin 4) :
    (lifted p * lorentz * (lifted q)ᵀ) i j = pairing (p i) (q j) := by
  simp [Matrix.mul_apply,lorentz,Matrix.diagonal_apply,Fin.sum_univ_four,lifted,
        Matrix.transpose_apply,coord,pairing,V.dot,div_eq_mul_inv]
  ring

/-- The distance data determine the product of any two signed normalized volumes. -/
theorem product_motion (g : Motion) (p q : Quad) :
    normVolume (g.toEquiv ∘ p) * normVolume (g.toEquiv ∘ q) = normVolume p * normVolume q := by
  have eq : lifted (g.toEquiv ∘ p) * lorentz * (lifted (g.toEquiv ∘ q))ᵀ =
      lifted p * lorentz * (lifted q)ᵀ := by
    ext i j
    rw [gram_apply,gram_apply]
    exact pairing_motion g _ _
  have h := congrArg Matrix.det eq
  simp only [Matrix.det_mul,Matrix.det_transpose] at h
  change normVolume (g.toEquiv ∘ p) * lorentz.det * normVolume (g.toEquiv ∘ q) =
      normVolume p * lorentz.det * normVolume q at h
  have sign : lorentz.det = -343 := by
    rw [lorentz,Matrix.det_diagonal,Fin.prod_univ_four]
    change (-7:ℝ) * (-7) * (-7) * 1 = -343
    norm_num
  rw [sign] at h
  linear_combination (-1/343:ℝ)*h

def Preserving (g : Motion) : Prop := ∀ p : Quad, 0 < volume (g.toEquiv ∘ p) ↔ 0 < volume p

/-- A single positively oriented affine basis determines the motion's sense. -/
theorem preserving_iff (g : Motion) (base : Quad) (hb : 0 < volume base) :
    Preserving g ↔ 0 < volume (g.toEquiv ∘ base) := by
  constructor
  · exact fun h => (h base).mpr hb
  · intro good p
    have hbN := (normVolume_pos base).mpr hb
    have hgN := (normVolume_pos (g.toEquiv ∘ base)).mpr good
    apply ((normVolume_pos (g.toEquiv ∘ p)).symm.trans ?_)
    have e := product_motion g base p
    apply Iff.trans ?_ (normVolume_pos p)
    calc
      0 < normVolume (g.toEquiv ∘ p) ↔ 0 < normVolume (g.toEquiv ∘ base)*normVolume (g.toEquiv ∘ p) :=
        (mul_pos_iff_of_pos_left hgN).symm
      _ ↔ 0 < normVolume base * normVolume p := by rw [e]
      _ ↔ 0 < normVolume p := mul_pos_iff_of_pos_left hbN

#print axioms product_motion
#print axioms preserving_iff
end Census.Geometry.Orientation
