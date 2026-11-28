import ArchiveOrientedModels
import ArchiveAmbientLower

namespace Census.ArchiveAmbient.Certified
open Geometry Geometry.Orientation

/-- Exact size of the proper-isometry preimage of the named full ambient classes. -/
theorem named_proper_card : Nat.card (ProperAbove realized)=10612 :=
  proper_count_of_distinct ArchiveAnchorArithmetic.Packet.original
    ArchiveAnchorArithmetic.Packet.size model distinct

/-- Orientation-preserving ambient equivalence on all eligible physical tilings. -/
theorem proper_lower : Nonempty (Fin 10612 ↪ Quotient oriented) :=
  embed_proper (by decide : 0<10612) named_proper_card

#print axioms named_proper_card
#print axioms proper_lower
end Census.ArchiveAmbient.Certified
