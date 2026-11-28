import OneCapOctantData
import OneCapResidueSample
import OneCapResidueGeo
import FlagStarArithmetic

/-! The computed normals are the three incident facet rows of each of
the 24 actual developed simplices in endpoint zero's tetrahedral residue at
state eleven. Consequently their tangent cones cover every real direction. -/
namespace Census.OneCap.SampleOctants
open VertexConeCover ConeTreeProgram FlagStarArithmetic Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def raw (j : Fin 24) (k h : Fin 3) : Int :=
  let row := ResidueSample.embed j
  prod (OneCap.adjoint (ResidueData.state row))
    (ResidueData.back (ResidueData.frameMat (ResidueData.frame row))) k.castSucc h.castSucc

theorem fast_actual (j : Fin 24) : ∀ k h, raw j k h = fast j k h := by
  fin_cases j <;> decide +kernel

theorem covers : Octants (fun j : Fin 24 =>
    normal (ResidueGeo.placed (ResidueSample.embed j)) 3) := by
  intro s
  apply relabelNormals (src := fast) _ (fast_covers s)
  intro j k
  obtain ⟨r,hr⟩ := k
  have go (i : Fin 3) (he : i.castSucc = r) :
      ∃ h, normal (ResidueGeo.placed (ResidueSample.embed j)) 3 ⟨r,hr⟩ = fast j h := by
    refine ⟨i,?_⟩
    funext k
    simp only [normal,ResidueGeo.adj,← he]
    exact fast_actual j i k
  fin_cases r
  · exact go 0 rfl
  · exact go 1 rfl
  · exact go 2 rfl
  · exact False.elim (hr rfl)

#print axioms covers
end Census.OneCap.SampleOctants
