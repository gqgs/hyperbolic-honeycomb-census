import GeometricLocalFanClosure
import GeometricLocalFanModel
import GeometricLocalFanEquality
import LocalFanMetricFaces
import LocalFanMetricWalls
import LocalFanMetricTargets
import LocalFanOriginalResult

namespace Census.Geometry.Recovery.SiteSphere.FanRecognition
open Census.LocalFanTrace Census.LocalFanTrace.Packet Machine

noncomputable def targetFaces (j : Fin 35) : Set (Set Triple) :=
  Set.range (fun i : VertexFan.Trace.TargetRows 732 (packet.target j) =>
    Set.range (VertexFan.Trace.coords packet (point PAt) i.val))

private theorem root_hit {X : Tiling} {o : Point} (f : AtSite X.val o) (kind : f.val.kind=.tetra) :
    VertexFan.Trace.Hit packet (point PAt) (registerFrame f.val) X o 0 := by
  refine ⟨f,?_⟩
  have rootA := congrArg Prod.fst Packet.anchor
  have rootB := congrArg (fun t : Metric.Z × Metric.Z × Metric.Z => t.2.1) Packet.anchor
  have rootC := congrArg (fun t : Metric.Z × Metric.Z × Metric.Z => t.2.2) Packet.anchor
  change PAt (packet.face 0).a=(Metric.scale,2*Metric.scale,2*Metric.scale) at rootA
  change PAt (packet.face 0).b=(2*Metric.scale,Metric.scale,2*Metric.scale) at rootB
  change PAt (packet.face 0).c=(2*Metric.scale,2*Metric.scale,Metric.scale) at rootC
  intro s
  rw [register_at_root _ kind]
  fin_cases s
  · change ((1,2,2) : Triple)=point PAt (packet.face 0).a
    norm_num [point,rootA,Metric.scale]
  · change ((2,1,2) : Triple)=point PAt (packet.face 0).b
    norm_num [point,rootB,Metric.scale]
  · change ((2,2,1) : Triple)=point PAt (packet.face 0).c
    norm_num [point,rootC,Metric.scale]

/-- Every eligible physical site link equals one of the thirty-five
explicit coordinate face sets after normalization at a tetrahedral flag. -/
theorem actual_anchored {X : Tiling} {o : Point} (f : AtSite X.val o) (kind : f.val.kind=.tetra) :
    ∃ j : Fin 35, Set.range (fun u : AtSite X.val o => VertexFan.vertexSet (registerFrame f.val) u.val)=
      targetFaces j := by
  let F := registerFrame f.val
  let H := VertexFan.Trace.Hit packet (point PAt) F X o
  let present (i : Nat) := i<732 ∧ H i
  have ortho := register_metric f.val kind
  have D := dictionary Packet.faces_ok
  have M : Model packet present := VertexFan.Trace.model D (register_bijective f.val kind).1 ortho
    (fun _ h => h) (fun r hr h =>
       wall_real Packet.faces_ok (Packet.walls_ok r hr) ortho h.2)
  obtain ⟨j,lt,each⟩ := Packet.classified M (show present 0 from ⟨by decide,root_hit f kind⟩)
  exact ⟨⟨j,lt⟩, VertexFan.Trace.target_rows_eq D (f.property ▸ f.val.isSite) (packet.target j)
    (fun i _ mem => (each i mem).2) (Packet.targets_size j lt)⟩

theorem actual_link {X : Tiling} {o : Point} (ho : site X.val o) :
    ∃ f : AtSite X.val o, f.val.kind=.tetra ∧ ∃ j : Fin 35,
      Set.range (fun u : AtSite X.val o => VertexFan.vertexSet (registerFrame f.val) u.val)=targetFaces j := by
  obtain ⟨f,kind,_,_⟩ := rational_frame ho
  exact ⟨f,kind,actual_anchored f kind⟩

#print axioms actual_anchored
#print axioms actual_link
end Census.Geometry.Recovery.SiteSphere.FanRecognition
