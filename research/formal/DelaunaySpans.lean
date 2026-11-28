import DelaunayIntersection
import SolidDiameters
namespace Census.Delaunay.Sphere
open Geometry Projective Set

private def samples : Kind → Fin 4 → Z3
  | .tetra => ![(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
  | .truncatedTetra => ![(3,1,1),(1,3,1),(1,1,3),(3,-1,-1)]
  | .truncatedOcta => ![(2,1,0),(2,-1,0),(-2,1,0),(2,0,1)]
private theorem present (k : Kind) (i : Fin 4) : samples k i ∈ sites k := by
  cases k <;> fin_cases i <;> decide +kernel

/-- Four explicit affinely independent model vertices suffice in each solid. -/
theorem modelSpans (k : Kind) : Spans (solid k) := by
  intro l vanishes x
  have e (i : Fin 4) : (V.mk (l 0) (l 1) (l 2)).dot (coord k (samples k i)) + l 3 = 0 := by
    rw [← affineLinear]
    let p := placedSite k _ (present k i)
    exact vanishes p (seedSolid ⟨_,present k i,rfl⟩)
  have a := e 0
  have b := e 1
  have c := e 2
  have d := e 3
  suffices l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 by
    simp [affineLinear,this.1,this.2.1,this.2.2.1,this.2.2.2,V.dot]
  cases k with
  | tetra =>
    change l 0 * ((1:Int)/(5:ℝ)) + l 1 * ((1:Int)/(5:ℝ)) + l 2 * ((1:Int)/(5:ℝ)) + l 3 = 0 at a
    change l 0 * ((1:Int)/(5:ℝ)) + l 1 * ((-1:Int)/(5:ℝ)) + l 2 * ((-1:Int)/(5:ℝ)) + l 3 = 0 at b
    change l 0 * ((-1:Int)/(5:ℝ)) + l 1 * ((1:Int)/(5:ℝ)) + l 2 * ((-1:Int)/(5:ℝ)) + l 3 = 0 at c
    change l 0 * ((-1:Int)/(5:ℝ)) + l 1 * ((-1:Int)/(5:ℝ)) + l 2 * ((1:Int)/(5:ℝ)) + l 3 = 0 at d
    norm_num at a b c d
    exact ⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d],by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  | truncatedTetra =>
    change l 0 * ((3:Int)/(9:ℝ)) + l 1 * ((1:Int)/(9:ℝ)) + l 2 * ((1:Int)/(9:ℝ)) + l 3 = 0 at a
    change l 0 * ((1:Int)/(9:ℝ)) + l 1 * ((3:Int)/(9:ℝ)) + l 2 * ((1:Int)/(9:ℝ)) + l 3 = 0 at b
    change l 0 * ((1:Int)/(9:ℝ)) + l 1 * ((1:Int)/(9:ℝ)) + l 2 * ((3:Int)/(9:ℝ)) + l 3 = 0 at c
    change l 0 * ((3:Int)/(9:ℝ)) + l 1 * ((-1:Int)/(9:ℝ)) + l 2 * ((-1:Int)/(9:ℝ)) + l 3 = 0 at d
    norm_num at a b c d
    exact ⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d],by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  | truncatedOcta =>
    change l 0 * ((2:Int)/(6:ℝ)) + l 1 * ((1:Int)/(6:ℝ)) + l 2 * ((0:Int)/(6:ℝ)) + l 3 = 0 at a
    change l 0 * ((2:Int)/(6:ℝ)) + l 1 * ((-1:Int)/(6:ℝ)) + l 2 * ((0:Int)/(6:ℝ)) + l 3 = 0 at b
    change l 0 * ((-2:Int)/(6:ℝ)) + l 1 * ((1:Int)/(6:ℝ)) + l 2 * ((0:Int)/(6:ℝ)) + l 3 = 0 at c
    change l 0 * ((2:Int)/(6:ℝ)) + l 1 * ((0:Int)/(6:ℝ)) + l 2 * ((1:Int)/(6:ℝ)) + l 3 = 0 at d
    norm_num at a b c d
    exact ⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d],by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩

/-- A projective Klein placement preserves full affine span via pullback
of the cutting form; normalization is by a positive time coordinate. -/
theorem placementSpans {U : Set Point} (full : Spans U) {P : Placement} (p : P.Valid) :
    Spans ((P.motion p).toEquiv '' U) := by
  intro l zeros x
  have pzero (z : Point) (hz : z ∈ U) : linear (pull P.forward l) (hom z.val) = 0 := by
    have q := zeros _ ⟨z,hz,rfl⟩
    change linear l (hom (act p.forwardSim z).val) = 0 at q
    rw [linear_act,div_eq_zero_iff] at q
    exact q.resolve_right (time_ne p.forwardSim z)
  obtain ⟨y,rfl⟩ := (P.motion p).toEquiv.surjective x
  change linear l (hom (act p.forwardSim y).val) = 0
  rw [linear_act,full _ pzero,zero_div]

#print axioms modelSpans
#print axioms placementSpans
end Census.Delaunay.Sphere
