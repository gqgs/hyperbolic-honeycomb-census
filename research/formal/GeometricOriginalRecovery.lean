import GeometricFanDictionaryRecovery
import GeometricForcedPresentations
import LocalQuotientActual
import OriginalChartAll

namespace Census.Geometry.Recovery.SelectorRecovery
open Machine LocalLinkTables LocalQuotient EndpointClassification EndpointRegister
open SiteSphere.ArchiveLink PhysicalChart

def DictionaryAt (c : Fin 4) (j : Fin (subsets (archive c)).length) : Prop :=
  ∀ a image, Raw.allowed (archive c) a image=true →
    let rel := PhysicalChart.Options.named (archive c) (quotientData c j).code a image
    PhysicalChart.Options.Collision rel ∨ ∃ i, PhysicalChart.Options.Represents (original c j) i rel

private theorem ordinary {X : Tiling} {o : Point} (c : Fin 4)
    (M : RootLink.Mark X o (graph (archive c))) (ho : site X.val o)
    (all : ∀ j, DictionaryAt c j) :
    ∃ j : Fin (subsets (archive c)).length, ∃ T : LocalLabels X (original c j), ∃ ids,
      EndpointPartition.Partition (original c j) ids ∧ ids.Nodup ∧ T.Fits ids := by
  obtain ⟨j,D,T,_,bij,labels,data⟩ := marked_ordinary c M ho
  have read (x) : (T.code (RootLink.label M x)).val=(quotientData c j).code x :=
    (congrArg Fin.val (labels x)).trans (data x)
  have hits := pointwise_of_dictionary M ho T bij.1 _ read (all j)
  exact ⟨j,T,T.cover_of_pointwise (supplied_laws (original_mem c j)) hits⟩

theorem ordinary_recovery {X : Tiling} {o : Point} (c : Fin 4) (h : IsClass X o (archive c))
    (ho : site X.val o) (all : ∀ j, DictionaryAt c j) (f : Geometry.Flag X.val) :
    ∃ s : Presentation, ambient.r X s.realized := by
  obtain ⟨M⟩ := mark_of_class h
  obtain ⟨j,T,ids,part,nd,fit⟩ := ordinary c M ho all
  have hp := original_mem c j
  have law := supplied_laws hp
  exact T.presentation hp law.layout law.clean part nd fit f

/-- Actual selections in each ordinary branch range over its own original
subgroup table. This permits applying the sixteen already proved empty tables. -/
theorem opposite_obstructed {X : Tiling} {o : Point} (ho : site X.val o)
    (all : ∀ j, DictionaryAt 3 j) : ¬ IsClass X o 3 := by
  intro h
  obtain ⟨M⟩ := mark_of_class h
  obtain ⟨j,T,ids,part,nd,fit⟩ := ordinary (X:=X) (o:=o) 3 M ho all
  have law := supplied_laws (original_mem 3 j)
  obtain ⟨out,member,_⟩ := T.selection law.layout law.clean part nd fit
  have small : j.val<16 := j.isLt
  let k : Fin 16 := ⟨j.val,small⟩
  have empty : ∀ k : Fin 16, (fullSolutions (original 3 ⟨k.val,k.isLt⟩)).length=0 := by
    intro i
    fin_cases i
    · exact OppositeBalance.empty0
    · exact OppositeBalance.empty1
    · exact OppositeBalance.empty2
    · exact OppositeBalance.empty3
    · exact OppositeBalance.empty4
    · exact OppositeBalance.empty5
    · exact OppositeBalance.empty6
    · exact OppositeBalance.empty7
    · exact OppositeBalance.empty8
    · exact OppositeBalance.empty9
    · exact OppositeBalance.empty10
    · exact OppositeBalance.empty11
    · exact OppositeBalance.empty12
    · exact OppositeBalance.empty13
    · exact OppositeBalance.empty14
    · exact OppositeBalance.empty15
  exact List.not_mem_nil ((List.length_eq_zero_iff.mp (empty k)) ▸ member)

/-- The finite projected-chart audit is the last geometric input here.
All conditions on the actual tiling are those in the definition of Tiling. -/
theorem recovery_of_dictionaries (all : ∀ c j, DictionaryAt c j) (X : Tiling) :
    ∃ s : Presentation, ambient.r X s.realized := by
  obtain ⟨C,mem,_⟩ := X.property.covers origin
  obtain ⟨f,_⟩ := flag_at_cell X ⟨C,mem⟩
  obtain ⟨c,h,_⟩ := unique_class f.isSite
  by_cases h4 : c.val<4
  · let b : Fin 4 := ⟨c.val,h4⟩
    exact ordinary_recovery b h f.isSite (all b) f
  · have bound := c.isLt
    have ends : c=(4 : Fin 6) ∨ c=(5 : Fin 6) := by
      rcases (show c.val=4 ∨ c.val=5 by omega) with q|q
      · exact Or.inl (Fin.ext q)
      · exact Or.inr (Fin.ext q)
    rcases ends with rfl|rfl
    · exact ForcedPhysical.selected_waterman f.isSite h
    · exact ForcedPhysical.selected_alternating f.isSite h

#print axioms opposite_obstructed
#print axioms recovery_of_dictionaries
end Census.Geometry.Recovery.SelectorRecovery
