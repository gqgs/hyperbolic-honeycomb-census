import GeometricFanDecagon
import GeometricVertexFanPlane

/-! A single degree-two chart on the normal quotient of a radius-three
vertex. All sector slopes become exact Gaussian factors in the same chart. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Orientation Machine

def chart (a b : Triple) : Triple →ₗ[ℝ] P2 where
  toFun v := (9*dot b v-dot a b*dot a v,3*triple a b v)
  map_add' v w := by ext <;> simp [dot,triple,cross] <;> ring
  map_smul' c v := by ext <;> simp [dot,triple,cross] <;> ring

theorem chart_axis (a b : Triple) (aa : dot a a=9) : chart a b a=0 := by
  have e : dot b a=dot a b := by simp [dot]; ring
  have z : triple a b a=0 := by simp [triple,cross,dot]; ring
  ext <;> simp [chart,aa,e,z] <;> ring

theorem chart_start (a b : Triple) (bb : dot b b=9) :
    chart a b b=(81-dot a b^2,0) := by
  have z : triple a b b=0 := by simp [triple,cross,dot]; ring
  ext <;> simp [chart,bb,z] <;> ring

theorem chart_forms (a b v w : Triple) (aa : dot a a=9) (bb : dot b b=9) :
    dot2 (chart a b v) (chart a b w) = (81-dot a b^2)*(9*dot v w-dot a v*dot a w) ∧
    det2 (chart a b v) (chart a b w) = (81-dot a b^2)*(3*triple a v w) := by
  let U (x : Triple) := dot a a*dot b x-dot a b*dot a x
  let D := dot a a*dot b b-dot a b^2
  have gram : U v*U w+dot a a*triple a b v*triple a b w=D*(dot a a*dot v w-dot a v*dot a w) := by
    simp [U,D,dot,triple,cross]; ring
  have area : U v*triple a b w-triple a b v*U w=D*triple a v w := by
    simp [U,D,dot,triple,cross]; ring
  dsimp only [U,D] at gram area
  rw [aa,bb] at gram area
  change _+_= _ ∧ _-_= _
  constructor
  · dsimp [chart]; linarith only [gram]
  · dsimp [chart]; linarith only [area]

theorem chart_native {Y : Family} (f : Geometry.Flag Y) (b : Triple) (bb : dot b b=9)
    (D : 0<81-dot (xyz3 f 0) b^2) :
    let a := xyz3 f 0; let v := chart a b (xyz3 f 1); let w := chart a b (xyz3 f 2)
    ∃ j : Fin 5, ∃ m : ℝ, 0<m ∧ dot2 v w=m*wedgeRe j ∧ |det2 v w|=m*wedgeIm j := by
  dsimp only
  let a := xyz3 f 0
  let v := xyz3 f 1
  let w := xyz3 f 2
  obtain ⟨rr,ii⟩ := chart_forms a b v w (xyz_norm f 0) bb
  have orth : dot (projectTangent a v) (projectTangent a w)=9*(9*dot v w-dot a v*dot a w) := by
    have eq : dot (projectTangent a v) (projectTangent a w)=81*dot v w+(dot a a-18)*dot a v*dot a w := by
      simp [dot,projectTangent]; ring
    rw [eq,show dot a a=9 from xyz_norm f 0]; ring
  have area : triple a (projectTangent a v) (projectTangent a w)=81*triple a v w := by
    simp [triple,cross,dot,projectTangent]; ring
  obtain ⟨j,m,mp,dr,di⟩ := wedge_rotation f
  change dot (projectTangent a v) (projectTangent a w)=_ at dr
  change |triple a (projectTangent a v) (projectTangent a w)|/3=_ at di
  rw [orth] at dr
  rw [area,abs_mul] at di
  rw [rr,ii,abs_mul,abs_of_pos D,abs_mul]
  norm_num1 at di ⊢
  refine ⟨j,(81-dot a b^2)*m/9,div_pos (mul_pos D mp) (by norm_num),?_,?_⟩
  · linear_combination (81-dot a b^2)/9 * dr
  · linear_combination (81-dot a b^2)/9 * di

theorem chart_wide {Y : Family} (f : Geometry.Flag Y) (b : Triple) (bb : dot b b=9)
    (D : 0<81-dot (xyz3 f 0) b^2) :
    let a := xyz3 f 0; let u := chart a b (xyz3 f 1); let v := chart a b (xyz3 f 2)
    0<dot2 u v ∧ 3*dot2 u v≤4*|det2 u v| := by
  obtain ⟨j,m,mp,h,k⟩ := chart_native f b bb D
  dsimp only; rw [h,k]
  have exacts : ∀ j : Fin 5, 0<wedgeRe j ∧ 3*wedgeRe j≤4*wedgeIm j := by decide +kernel
  obtain ⟨r,bound⟩ := exacts j
  refine ⟨mul_pos mp (by exact_mod_cast r),?_⟩
  have eq : (3:ℝ)*(wedgeRe j:ℝ)≤4*(wedgeIm j:ℝ) := by exact_mod_cast bound
  linarith only [mul_le_mul_of_nonneg_left eq mp.le]

#print axioms chart_native
#print axioms chart_wide
end Census.Geometry.Recovery.SiteSphere.VertexFan
