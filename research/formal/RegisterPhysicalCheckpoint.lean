import RegisterPhysicalProofs.T10
import RegisterPhysicalProofs.T11
import RegisterPhysicalProofs.T12
import RegisterPhysicalProofs.T13

/-! Every rank-two template in the seventeen-entry marked library has a
physical kernel certificate. The four entries have 12, 16, 24 and 24 flags. -/
namespace Census.RegisterPhysical
open RegisterMarks

def rankTwo : (t : Fin 17) → (library t).omitted = 2 → GeometryOf (library t)
  | ⟨0,_⟩,h => False.elim ((by decide : (library 0).omitted ≠ 2) h)
  | ⟨1,_⟩,h => False.elim ((by decide : (library 1).omitted ≠ 2) h)
  | ⟨2,_⟩,h => False.elim ((by decide : (library 2).omitted ≠ 2) h)
  | ⟨3,_⟩,h => False.elim ((by decide : (library 3).omitted ≠ 2) h)
  | ⟨4,_⟩,h => False.elim ((by decide : (library 4).omitted ≠ 2) h)
  | ⟨5,_⟩,h => False.elim ((by decide : (library 5).omitted ≠ 2) h)
  | ⟨6,_⟩,h => False.elim ((by decide : (library 6).omitted ≠ 2) h)
  | ⟨7,_⟩,h => False.elim ((by decide : (library 7).omitted ≠ 2) h)
  | ⟨8,_⟩,h => False.elim ((by decide : (library 8).omitted ≠ 2) h)
  | ⟨9,_⟩,h => False.elim ((by decide : (library 9).omitted ≠ 2) h)
  | ⟨10,_⟩,_ => physical10
  | ⟨11,_⟩,_ => physical11
  | ⟨12,_⟩,_ => physical12
  | ⟨13,_⟩,_ => physical13
  | ⟨14,_⟩,h => False.elim ((by decide : (library 14).omitted ≠ 2) h)
  | ⟨15,_⟩,h => False.elim ((by decide : (library 15).omitted ≠ 2) h)
  | ⟨16,_⟩,h => False.elim ((by decide : (library 16).omitted ≠ 2) h)
  | ⟨n+17,h⟩,_ => False.elim (by omega)

#print axioms rankTwo
end Census.RegisterPhysical
