import EndpointGeometricCongruence

namespace Census.EndpointClassification
open Geometry EndpointLanguage EndpointRegister RegisterMarks UniversalSite

/-- A finite index in the original table, its selector list, and its set of flags. -/
abbrev Presentation := (i : Fin suppliedTables.length) ×
  (_ : Fin (fullSolutions (suppliedTables.get i)).length) × Fin (suppliedTables.get i).n

namespace Presentation

def table (s : Presentation) := suppliedTables.get s.1
def ids (s : Presentation) := (fullSolutions s.table).get s.2.1
theorem supplied (s : Presentation) : s.table ∈ suppliedTables := List.get_mem _ _
theorem member (s : Presentation) : s.ids ∈ fullSolutions s.table := List.get_mem _ _
def base (s : Presentation) : Fin s.table.n := s.2.2
def word (s : Presentation) : Nat := (assembled s.table s.ids).getD 0

theorem assembly (s : Presentation) : assembled s.table s.ids = some s.word := by
  obtain ⟨e,h,rest⟩ := eligible_of_solution s.supplied s.member
  simp [word,h]

def accepted (s : Presentation) : Accepted s.table s.word := of_table s.supplied (by
  have ok := (List.mem_filter.mp s.member).2
  simpa only [valid,s.assembly] using ok)

theorem global (s : Presentation) :
    Develops s.supplied s.accepted s.base ∧ Eligible (family s.supplied s.accepted s.base) := by
  obtain ⟨e,h,a,all⟩ := eligible_of_solution s.supplied s.member
  have he := Option.some.inj (h.symm.trans s.assembly)
  subst e
  exact ⟨(all s.base).1,(all s.base).2.2⟩

def realized (s : Presentation) : Tiling := ⟨_,s.global.2⟩

def compare (s t : Presentation) : Bool := compareRoots s.accepted t.accepted s.base

theorem compare_iff (s t : Presentation) :
    s.compare t = true ↔ ambient.r s.realized t.realized :=
  (ambient_iff_compare s.supplied _ t.supplied _ s.global.1 s.global.2 t.global.1 t.global.2).symm

def obs : Setoid Presentation where
  r s t := s.compare t = true
  iseqv := ⟨fun s => (compare_iff s s).mpr (ambient.refl _),
    fun {s t} st => (compare_iff t s).mpr (ambient.symm ((compare_iff s t).mp st)),
    fun {s t u} st tu => (compare_iff s u).mpr
      (ambient.trans ((compare_iff s t).mp st) ((compare_iff t u).mp tu))⟩

def classOf (s : Presentation) : Classes := Quotient.mk ambient s.realized

def descend : Quotient obs → Classes := Quotient.lift classOf
  (fun s t h => Quotient.sound ((compare_iff s t).mp h))

theorem faithful : Function.Injective descend := by
  intro a b
  induction a using Quotient.inductionOn with | _ s =>
    induction b using Quotient.inductionOn with | _ t =>
      exact fun h => Quotient.sound ((compare_iff s t).mpr (Quotient.exact h))

/-- Full ambient classes attained by any supplied system, including all different markings. -/
noncomputable def realizedEquiv : Quotient obs ≃ Set.range classOf := by
  let f : Quotient obs → Set.range classOf := fun q => ⟨descend q, by
    induction q using Quotient.inductionOn with | _ s => exact ⟨s,rfl⟩⟩
  apply Equiv.ofBijective f
  refine ⟨fun _ _ eq => faithful (congrArg Subtype.val eq),?_⟩
  rintro ⟨_,s,rfl⟩
  exact ⟨Quotient.mk _ s,rfl⟩

theorem finite_realized : Finite (Set.range classOf) :=
  Finite.of_surjective (fun s : Presentation => (⟨classOf s,s,rfl⟩ : Set.range classOf))
    (by rintro ⟨_,s,rfl⟩; exact ⟨s,rfl⟩)

/-- Geometric coverage of the finite register is the remaining surjectivity obligation. -/
theorem onto_iff : Function.Surjective descend ↔
    ∀ X : Tiling, ∃ s : Presentation, ambient.r s.realized X := by
  constructor
  · intro onto X
    obtain ⟨q,h⟩ := onto (Quotient.mk ambient X)
    induction q using Quotient.inductionOn with | _ s => exact ⟨s,Quotient.exact h⟩
  · intro recover q
    induction q using Quotient.inductionOn with
    | _ X =>
      obtain ⟨s,h⟩ := recover X
      exact ⟨Quotient.mk obs s,Quotient.sound h⟩

theorem census_of_recovery_and_count
    (recover : ∀ X : Tiling, ∃ s : Presentation, ambient.r s.realized X)
    (count : Nonempty (Quotient obs ≃ Fin 10242)) : CensusClaim := by
  obtain ⟨e⟩ := count
  exact ⟨(Equiv.ofBijective descend ⟨faithful,onto_iff.mpr recover⟩).symm.trans e⟩

#print axioms faithful
#print axioms realizedEquiv
#print axioms finite_realized
#print axioms onto_iff
#print axioms census_of_recovery_and_count
end Presentation
end Census.EndpointClassification
