import NamedOrientedFiber
import ArchiveAmbient
import ArchiveOrientationRecord

namespace Census.ArchiveAmbient
open Geometry Geometry.Orientation ArchiveAnchorArithmetic ArchiveOrientation

theorem model_sense {r : Reading} (M : Model r) :
    ¬HasImproper (⟨_,M.elig⟩ : Tiling) ↔ preservingRecord r.name := by
  rcases M with ⟨p,identified,hp,ids,good,bits,e,ass,a,q,dev,elig⟩
  have t : ArchiveNamedMarkings.tableFor r.name.1=some p := identified
  rw [record_realization t hp good bits q]
  have word : e = EndpointLanguage.packed hp good :=
    Option.some.inj (ass.symm.trans (EndpointLanguage.assembly hp good))
  subst e
  change ¬HasImproper (EndpointLanguage.tiling hp good q) ↔ Preserves hp good q
  unfold HasImproper Preserves
  push_neg
  rfl

/-- All proper classes whose full class comes from these 10,242 records.
The sole uninstantiated hypothesis in this generic lemma is their full ambient distinctness. -/
theorem proper_count_of_distinct {xs : List Reading} (literal : xs.map Reading.name=Archive.records)
    (size : xs.length=10242) (M : ∀ i : Fin xs.length, Model (xs.get i))
    (distinct : Function.Injective (fun i => Quotient.mk ambient (tiling M i))) :
    Nat.card (ProperAbove (tiling M))=10612 := by
  classical
  let p (r : Reading) := decide (preservingRecord r.name)
  have marked : xs.countP p=370 := by
    have eq := archive_orientation
    rw [←literal,List.countP_map] at eq
    exact eq
  have sense (i : Fin xs.length) : ¬HasImproper (tiling M i) ↔ p (xs.get i)=true := by
    simpa only [p,decide_eq_true_eq] using model_sense (M i)
  rw [properAbove_card xs p (tiling M) distinct sense,size,marked]

#print axioms model_sense
#print axioms proper_count_of_distinct
end Census.ArchiveAmbient
