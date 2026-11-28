import ArchiveAmbientPresentations
import ArchiveAnchorPacketRoot
import ArchiveAnchorStaticNamed

namespace Census.ArchiveAmbient.Certified
open Geometry ArchiveAnchorArithmetic ArchiveAnchorArithmetic.Packet ArchiveAnchorStatic.Certificate

abbrev Position := Fin readings.length
abbrev record (i : Position) := readings.get i
noncomputable def model (i : Position) : Model (record i) := chosen original i
noncomputable def realized (i : Position) : Tiling := ArchiveAmbient.tiling model i
noncomputable def ambientClass (i : Position) : Classes := Quotient.mk ambient (realized i)

private theorem semantics (S : ∀ i : Position, Model (record i)) (i : Position) :
    Typed S layout classifier caseSetup caseWidth linkOf i := by
  obtain ⟨F,ok,width,links⟩ := table (S i).identified
  exact ⟨⟨F,ok⟩,width,links⟩

private theorem numbers (i : Position) :
    ArchiveAnchorArithmetic.valid (layout (record i).tag).roots (layout (record i).tag).probes
      (record i).row=true ∧ permitted (layout (record i).tag) (record i)=true :=
  let h := checked_record checked i
  ⟨h.1,h.2.1⟩

theorem original_record (i : Position) : (record i).name∈Archive.records :=
  original ▸ List.mem_map_of_mem (readings.get_mem i)

/-- Each choice of original selector witnesses and developed base flags
for all named records gives a pairwise incongruent geometric family. -/
theorem distinct_of_models (S : ∀ i : Position, Model (record i)) :
    Function.Injective (fun i => Quotient.mk ambient (ArchiveAmbient.tiling S i)) := by
  intro i j eq
  exact unique (code_eq_of_ambient S layout classifier caseSetup caseWidth linkOf
    (semantics S) numbers (Quotient.exact eq))

theorem distinct : Function.Injective ambientClass := distinct_of_models model

private theorem reindex {m n : Nat} {X : Type*} (f : Fin m → X)
    (injective : Function.Injective f) (size_eq : m=n) : Nonempty (Fin n ↪ X) := by
  cases size_eq
  exact ⟨⟨f,injective⟩⟩

theorem lower : Nonempty (Fin 10242 ↪ Classes) :=
  reindex ambientClass distinct size

/-- The same lower bound holds inside the subfamily actually attained by the
35 supplied tables and hence for its finite observation quotient. -/
theorem attained_lower : Nonempty (Fin 10242 ↪ Set.range EndpointClassification.Presentation.classOf) := by
  let f : Position → Set.range EndpointClassification.Presentation.classOf :=
    fun i => ⟨ambientClass i,(model i).attained⟩
  apply reindex f _ size
  intro i j eq
  exact distinct (congrArg Subtype.val eq)

theorem presentation_lower : Nonempty (Fin 10242 ↪ Quotient EndpointClassification.Presentation.obs) := by
  obtain ⟨g⟩ := attained_lower
  exact ⟨g.trans EndpointClassification.Presentation.realizedEquiv.symm.toEmbedding⟩

#print axioms attained_lower
#print axioms presentation_lower
#print axioms original_record
#print axioms distinct_of_models
#print axioms distinct
#print axioms lower
end Census.ArchiveAmbient.Certified
