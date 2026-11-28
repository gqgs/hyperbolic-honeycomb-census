import GeometricPhysicalChartOptions

namespace Census.Geometry.Recovery.PhysicalChart.Options
open Census.LocalLinkTables
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private instance (c : Case) (a : Fin 30) : Decidable (VertexLaw c a) := by
  unfold VertexLaw
  infer_instance

private instance (c : Case) (x : Flag) : Decidable (OffsetLaw c x) := by
  unfold OffsetLaw
  infer_instance

theorem vertexLaws : ∀ (c : Case) (a : Fin 30), VertexLaw c a := by decide +kernel
theorem offsetLaws : ∀ (c : Case) (x : Flag), OffsetLaw c x := by decide +kernel

#print axioms vertexLaws
#print axioms offsetLaws
end Census.Geometry.Recovery.PhysicalChart.Options
