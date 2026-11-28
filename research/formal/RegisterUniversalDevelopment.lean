import RegisterUniversalMarks
import RegisterPhysicalLibrary

/-! Every raw marked solution develops to flag tetrahedra throughout the
Klein ball. The theorem applies without enumerating any endpoint lists. -/
namespace Census.RegisterMarks
open EndpointRegister

theorem flags_of_solution {p : Problem} (hp : p ∈ suppliedTables)
    {ids : List Nat} (good : ids ∈ fullSolutions p) :
    ∃ e, assembled p ids = some e ∧ ∃ a : Accepted p e, ∀ q : Fin p.n,
      Develops hp a q ∧ FaceToFace hp a q :=
  flags_of_physical_templates RegisterPhysical.physical hp good

#print axioms flags_of_solution
end Census.RegisterMarks
