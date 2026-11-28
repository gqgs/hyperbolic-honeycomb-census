import GeometricOriginalRecovery
import GeometricPhysicalChartDictionaries

namespace Census.Geometry.Recovery.SelectorRecovery
open EndpointClassification SiteSphere.ArchiveLink
open Machine LocalLinkTables LocalQuotient EndpointRegister

/-- For any ordinary link marking, recover the actual stabilizer, table index
and accepted original selector. Its literal packed word implements rank zero
on every ambient flag orbit, with the original quotient numbering. -/
theorem ordinary_selector {X : Tiling} {o : Point} (c : Fin 4)
    (M : RootLink.Mark X o (graph (archive c))) (ho : site X.val o) :
    ∃ j : Fin (subsets (archive c)).length, ∃ T : LocalLabels X (original c j),
      (∀ i : Fin (LocalLinkTables.order (archive c)),
        ((subsets (archive c)).get j).testBit i.val = true ↔
          symmetry (archive c) i ∈ RootLink.ambient M) ∧
      Function.Bijective T.code ∧
      (∀ x, (T.code (RootLink.label M x)).val = (quotientData c j).code x) ∧
      ∃ out ∈ fullSolutions (original c j), ∃ e, assembled (original c j) out = some e ∧
        ∀ z, slot e (T.code z) = (T.code (rank X 0 z)).val := by
  obtain ⟨j,D,T,stabilizer,bij,labels,data⟩ := marked_ordinary c M ho
  have read (x) : (T.code (RootLink.label M x)).val = (quotientData c j).code x :=
    (congrArg Fin.val (labels x)).trans (data x)
  have hits := pointwise_of_dictionary M ho T bij.1 _ read (PhysicalChart.Options.chart_option c j)
  have law := supplied_laws (original_mem c j)
  obtain ⟨ids,part,nd,fit⟩ := T.cover_of_pointwise law hits
  obtain ⟨out,member,_,e,assembly,installs⟩ := T.selection law.layout law.clean part nd fit
  exact ⟨j,T,stabilizer,bij,read,out,member,e,assembly,installs⟩


/-- Unrestricted in the specified eligible family: every geometric tiling
is globally congruent to an actual original supplied selector presentation. -/
theorem physical_to_original (X : Tiling) : ∃ s : Presentation, ambient.r X s.realized :=
  recovery_of_dictionaries (fun c j => PhysicalChart.Options.chart_option c j) X

theorem no_opposite {X : Tiling} {o : Point} (ho : site X.val o) : ¬ IsClass X o 3 :=
  opposite_obstructed ho (fun j => PhysicalChart.Options.chart_option 3 j)

/-- Surjectivity is onto all geometric ambient classes. The supplying
domain includes all original selectors, with their multiple markings. -/
theorem original_onto : Function.Surjective Presentation.classOf := by
  intro q
  induction q using Quotient.inductionOn with
  | _ X =>
    obtain ⟨s,h⟩ := physical_to_original X
    exact ⟨s,Quotient.sound (ambient.symm h)⟩

/-- Quotienting the original supplied selectors by equality of all rooted
observations gives exactly the geometric ambient-isometry quotient. -/
noncomputable def original_classes : Quotient Presentation.obs ≃ Classes :=
  Equiv.ofBijective Presentation.descend ⟨Presentation.faithful,Presentation.onto_iff.mpr
    (fun X => by obtain ⟨s,h⟩ := physical_to_original X; exact ⟨s,ambient.symm h⟩)⟩

theorem finite_full : Finite Classes := Finite.of_surjective Presentation.classOf original_onto

#print axioms ordinary_selector
#print axioms finite_full
#print axioms physical_to_original
#print axioms no_opposite
#print axioms original_onto
#print axioms original_classes
end Census.Geometry.Recovery.SelectorRecovery
