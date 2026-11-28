import ArchiveProperLower

namespace Census.ArchiveAmbient.Certified
open Geometry Geometry.Orientation
open EndpointClassification

theorem named_full_card : Nat.card (Set.range ambientClass)=10242 := by
  rw [Nat.card_range_of_injective distinct,Nat.card_fin,ArchiveAnchorArithmetic.Packet.size]

private noncomputable def ambientIndex : Position ≃ Fin 10242 :=
  finCongr ArchiveAnchorArithmetic.Packet.size

private noncomputable def properIndex : ProperAbove realized ≃ Fin 10612 :=
  (Nat.equivFinOfCardPos (by rw [named_proper_card]; decide)).trans (finCongr named_proper_card)

/-- Every full ambient class is represented by an original named record. -/
def Covers := Function.Surjective ambientClass

theorem full_iff : CensusClaim ↔ Covers := by
  constructor
  · rintro ⟨e⟩
    exact (Finite.injective_iff_surjective_of_equiv (ambientIndex.trans e.symm)).mp distinct
  · intro all
    exact ⟨(Equiv.ofBijective ambientClass ⟨distinct,all⟩).symm.trans ambientIndex⟩

theorem proper_iff : OrientedCensusClaim ↔ Covers := by
  classical
  let inc : ProperAbove realized → Quotient oriented := Subtype.val
  letI : Finite (ProperAbove realized) := Finite.of_equiv _ properIndex.symm
  have inj : Function.Injective inc := Subtype.val_injective
  constructor
  · rintro ⟨e⟩
    have onto := (Finite.injective_iff_surjective_of_equiv (properIndex.trans e.symm)).mp inj
    intro k
    refine Quotient.inductionOn k ?_
    intro X
    obtain ⟨y,hy⟩ := onto (Quotient.mk oriented X)
    obtain ⟨i,hi⟩ := y.property
    exact ⟨i,hi.symm.trans (congrArg forgetOrientation hy)⟩
  · intro all
    have onto : Function.Surjective inc := by
      intro y
      obtain ⟨i,hi⟩ := all (forgetOrientation y)
      exact ⟨⟨y,i,hi.symm⟩,rfl⟩
    exact ⟨(Equiv.ofBijective inc ⟨inj,onto⟩).symm.trans properIndex⟩

/-- Separates geometric recovery at an arbitrary site from exhaustion and
classification of the unmarked geometric images of the supplied selectors. -/
theorem covers_iff_recovery_and_archive : Covers ↔
    Function.Surjective Presentation.classOf ∧
      (∀ s : Presentation, ∃ i : Position, ambientClass i=Presentation.classOf s) := by
  constructor
  · intro all
    constructor
    · intro k
      obtain ⟨i,eq⟩ := all k
      obtain ⟨s,hs⟩ := (model i).attained
      exact ⟨s,hs.trans eq⟩
    · exact fun s => all _
  · rintro ⟨recovery,archive⟩ k
    obtain ⟨s,hs⟩ := recovery k
    obtain ⟨i,hi⟩ := archive s
    exact ⟨i,hi.trans hs⟩

#print axioms named_full_card
#print axioms full_iff
#print axioms proper_iff
#print axioms covers_iff_recovery_and_archive
end Census.ArchiveAmbient.Certified
