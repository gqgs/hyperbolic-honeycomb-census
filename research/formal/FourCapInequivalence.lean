import FourCapPairObstruction
import FourCapTiling

/-! The two independently developed eligible families determine distinct
classes under the full ambient isometry relation. -/
namespace Census.FourCap
open Geometry

theorem witnessA_site : site family witnessA :=
  (site_iff _).mpr ⟨generator 0,rfl⟩

theorem witnessB_site : site family witnessB :=
  (site_iff _).mpr ⟨generator 3 * generator 0,rfl⟩

theorem inequivalent_waterman : ¬ ∃ g : Motion, maps g family Waterman.family :=
  witness_family_obstruction witnessA_site witnessB_site

theorem distinct_classes :
    Quotient.mk ambient fourCapTiling ≠ Quotient.mk ambient Waterman.watermanTiling :=
  fun eq => inequivalent_waterman (Quotient.exact eq)

theorem nontrivial_classes : Nontrivial Classes :=
  ⟨_,_,distinct_classes⟩

#print axioms inequivalent_waterman
#print axioms distinct_classes
end Census.FourCap
