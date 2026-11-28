import OneCapCoarseOfPackets
import OneCapBulkGeometry

namespace Census.OneCap.Bulk
theorem coarseAssembles (e : Fin 2) (q : Fin 56) : Coarse.Assembles e q :=
  coarseAssemblesOfPackets packet (fun _ _ => rfl) e q

#print axioms coarseAssembles
end Census.OneCap.Bulk
