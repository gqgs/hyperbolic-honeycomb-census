import OneCapComponentPacket
import OneCapBulkSelection

namespace Census.OneCap
namespace ResidueGeo.Packet
def retype {J : Type*} {e e' : Fin 2} {a a' : Fin 4} (P : Packet e a J)
    (he : e=e') (ha : a=a') : Packet e' a' J := by
  cases he
  cases ha
  exact P

theorem state_retype {J : Type*} {e e' : Fin 2} {a a' : Fin 4} (P : Packet e a J)
    (he : e=e') (ha : a=a') (i : J) :
    ResidueData.state ((P.retype he ha).embed i) = ResidueData.state (P.embed i) := by
  cases he
  cases ha
  rfl
end ResidueGeo.Packet

namespace Bulk
abbrev PacketFamily := ∀ b : ComponentId, ResidueGeo.Packet (endpoint b) (omitted b) (Row b)
def selectedPacket (packets : PacketFamily) (e : Fin 2) (a : Fin 4) (p : Fin 56) :
    ResidueGeo.Packet e a (Row (selected e a p)) :=
  (packets (selected e a p)).retype (selected_spec e a p).1 (selected_spec e a p).2.1

theorem selectedPacketState (packets : PacketFamily) (sameRows : ∀ b i, (packets b).embed i = embed b i)
    (e : Fin 2) (a : Fin 4) (p : Fin 56) :
    ResidueData.state ((selectedPacket packets e a p).embed (selectedRow e a p)) = p := by
  unfold selectedPacket
  rw [ResidueGeo.Packet.state_retype,sameRows]
  exact (selected_spec e a p).2.2
end Bulk
end Census.OneCap
