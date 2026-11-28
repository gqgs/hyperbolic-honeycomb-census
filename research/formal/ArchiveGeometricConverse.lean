import GeometricSuppliedConverse
import ArchiveCensusReduction
import EndpointRawChoice

namespace Census.ArchiveAmbient.Certified
open Geometry Geometry.Orientation EndpointClassification
open Geometry.Recovery.SelectorRecovery

/-- The remaining full and proper census test ranges only over original finite selectors. -/
def AllOriginalNamed : Prop :=
  ∀ s : Presentation, ∃ i : Position, ambientClass i = s.classOf

theorem covers_iff_original_named : Covers ↔ AllOriginalNamed :=
  covers_iff_recovery_and_archive.trans ⟨And.right, fun h => ⟨original_onto, h⟩⟩

theorem full_iff_original_named : CensusClaim ↔ AllOriginalNamed :=
  full_iff.trans covers_iff_original_named

theorem proper_iff_original_named : OrientedCensusClaim ↔ AllOriginalNamed :=
  proper_iff.trans covers_iff_original_named

/-- An original marked witness for each named geometric model. The finite
comparison theorem below works for every such selection of witnesses. -/
noncomputable def namedWitness (i : Position) : Presentation := (model i).attained.choose

theorem witness_class (i : Position) : (namedWitness i).classOf = ambientClass i :=
  (model i).attained.choose_spec

theorem named_iff_raw_comparisons (f : Position → Presentation)
    (h : ∀ i, (f i).classOf = ambientClass i) :
    AllOriginalNamed ↔ ∀ r : RawChoice, ∃ i, r.atZero.compare (f i) = true := by
  rw [← RawChoice.all_iff_compare f]
  simp only [h, AllOriginalNamed]

theorem unrestricted_iff_raw :
    (CensusClaim ↔ ∀ r : RawChoice, ∃ i, r.atZero.compare (namedWitness i) = true) ∧
    (OrientedCensusClaim ↔ ∀ r : RawChoice, ∃ i, r.atZero.compare (namedWitness i) = true) :=
  ⟨full_iff_original_named.trans (named_iff_raw_comparisons _ witness_class),
   proper_iff_original_named.trans (named_iff_raw_comparisons _ witness_class)⟩

/-- Allow both choices of handedness for each selected physical family. -/
def properClassOf (z : Presentation × Bool) : Quotient oriented :=
  if z.2 then Quotient.mk oriented (mirrorTiling z.1.realized)
  else Quotient.mk oriented z.1.realized

theorem original_proper_onto : Function.Surjective properClassOf := by
  intro q
  induction q using Quotient.inductionOn with
  | _ X =>
    obtain ⟨s,h⟩ := physical_to_original X
    rcases full_class_cases (ambient.symm h) with h|h
    · exact ⟨(s,false),Quotient.sound h⟩
    · exact ⟨(s,true),Quotient.sound h⟩

theorem finite_proper : Finite (Quotient oriented) :=
  Finite.of_surjective properClassOf original_proper_onto

theorem lower_cardinalities : 10242 ≤ Nat.card Classes ∧ 10612 ≤ Nat.card (Quotient oriented) := by
  letI := finite_full
  letI := finite_proper
  obtain ⟨f⟩ := lower
  obtain ⟨g⟩ := proper_lower
  exact ⟨by simpa using Nat.card_le_card_of_injective f f.injective,
    by simpa using Nat.card_le_card_of_injective g g.injective⟩

#print axioms covers_iff_original_named
#print axioms full_iff_original_named
#print axioms proper_iff_original_named
#print axioms unrestricted_iff_raw
#print axioms original_proper_onto
#print axioms finite_proper
#print axioms lower_cardinalities
end Census.ArchiveAmbient.Certified
