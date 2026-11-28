import OneCapCoarseEligible
import OneCapRootStar
import OneCapRootFaces
import OneCapCoarseOfPackets
import OneCapPacketDevelopment

/-! The finite geometric obligations for complete one-cap model-cell
realization are the packets over the given physical rank-table rows. -/
namespace Census.OneCap
open Geometry Coarse Bulk Set

theorem rooted_eligible_of_packets (packets : PacketFamily)
    (sameRows : ∀ b i, (packets b).embed i = embed b i) (e : Fin 2) : Eligible (Coarse.family e 0) ∧ OriginStar e := by
  obtain ⟨h,same,finite,covered⟩ := developmentFromPackets e 0 (J:=fun p a => Row (selected e a p))
    (fun p a => selectedPacket packets e a p)
    (fun p a => selectedRow e a p) (fun p a => selectedPacketState packets sameRows e a p)
  have inj : Function.Injective ((models e).panels (certifiedWindows e 0)).develop := by
    intro x y eq
    apply h.injective
    simpa only [same] using eq
  have assembly := coarseAssemblesOfPackets packets sameRows e 0
  have star : OriginStar e := atOrigin _ inj assembly
  exact ⟨eligible_of_root e assembly star _ inj finite covered rootCell_faces,star⟩

theorem eligible_of_packets (packets : PacketFamily)
    (sameRows : ∀ b i, (packets b).embed i = embed b i) (e : Fin 2) : Eligible (Coarse.family e 0) :=
  (rooted_eligible_of_packets packets sameRows e).1

#print axioms eligible_of_packets
end Census.OneCap
