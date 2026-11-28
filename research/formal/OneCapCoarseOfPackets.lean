import OneCapCoarseFamily
import OneCapSelectedPackets

namespace Census.OneCap.Bulk
/-- Apply the rank-three component certificate selected at the *actual*
flag state. Each point of the whole owner is reached without changing
the owner along the witness gallery. -/
theorem coarseAssemblesOfPackets (packets : PacketFamily)
    (sameRows : ∀ b i, (packets b).embed i=embed b i) (e : Fin 2) (q : Fin 56) :
    Coarse.Assembles e q := by
  intro u x hx
  let p := u.val.1
  let T := selectedPacket packets e 3 p
  let i := selectedRow e 3 p
  have state : u.val.1 = T.component.state i := (selectedPacketState packets sameRows e 3 p).symm
  exact Coarse.reached_owner T u i state hx

#print axioms coarseAssemblesOfPackets
end Census.OneCap.Bulk
