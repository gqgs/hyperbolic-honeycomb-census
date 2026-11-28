import GeometricProjectedOption
import GeometricPhysicalChartOriginal
import GeometricPhysicalChartRelation

namespace Census.Geometry.Recovery.SelectorRecovery
open Machine EdgeFan PhysicalChart EndpointPartition EndpointRegister EndpointClassification
variable {X : Tiling} {o : Point} {c : Fin 6} {p : Problem}

/-- Compare the literal pairs on a proposed fan with the physical relation
using both directions of the edge and all flags in its fiber. -/
private theorem relate (M : RootLink.Mark X o (LocalLinkTables.graph c)) (D : LocalLabels X p)
    (q : LocalLinkTables.Flag → Nat) (read : ∀ t, (D.code (RootLink.label M t)).val=q t)
    {y v : Point} (C : Chart X o y v) (a : Fin 30) (image : LocalLinkTables.Flag)
    (actual : ∀ u w, EdgeFan.pairs C u w ↔ Raw.pairs M a image u w) :
    PhysicalChart.Options.named c q a image = D.imagePairs C := by
  funext x y
  apply propext
  constructor
  · rintro ⟨t,axis,⟨h,k⟩|⟨h,k⟩⟩
    · exact ⟨_,_,(read _).trans h,(read _).trans k,(actual _ _).mpr ⟨t,axis,Or.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨_,_,(read _).trans k,(read _).trans h,(actual _ _).mpr ⟨t,axis,Or.inr ⟨rfl,rfl⟩⟩⟩
  · rintro ⟨u,w,ux,wy,h⟩
    obtain ⟨t,axis,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (actual u w).mp h
    · exact ⟨t,axis,Or.inl ⟨(read _).symm.trans ux,(read _).symm.trans wy⟩⟩
    · exact ⟨t,axis,Or.inr ⟨(read _).symm.trans wy,(read _).symm.trans ux⟩⟩

/-- A verified collision-or-option dictionary on the original finite link
suffices for the physical converse, with no simultaneous chart choices. -/
theorem pointwise_of_dictionary (M : RootLink.Mark X o (LocalLinkTables.graph c)) (ho : site X.val o)
    (D : LocalLabels X p) (inj : Function.Injective D.code) (q : LocalLinkTables.Flag → Nat)
    (read : ∀ t, (D.code (RootLink.label M t)).val=q t)
    (dictionary : ∀ a image, Raw.allowed c a image=true →
      let rel := PhysicalChart.Options.named c q a image
      PhysicalChart.Options.Collision rel ∨ ∃ i, PhysicalChart.Options.Represents p i rel)
    : ∀ z, ∃ i<p.options.size, active p (D.code z) i=true ∧ D.agrees i := by
  intro z
  obtain ⟨u,hu⟩ := root_rep X ho z
  let g : Fiber X o (u.val.neighbor 0) := ⟨u.val,u.property,rfl⟩
  obtain ⟨v,⟨C⟩⟩ := chart_exists g
  obtain ⟨image,ok,actual⟩ := Raw.encode_pairs M C g
  let a := Raw.axis c (row M g)
  have check := dictionary a image ok
  dsimp only at check
  rw [relate M D q read C a image actual] at check
  have hit := D.option_of_chart inj C g check
  change (∃ i<p.options.size, active p (D.code (project u.val)) i=true ∧ D.agrees i) at hit
  rwa [hu] at hit


theorem presentation_of_dictionary (M : RootLink.Mark X o (LocalLinkTables.graph c)) (ho : site X.val o)
    (D : LocalLabels X p) (inj : Function.Injective D.code) (q : LocalLinkTables.Flag → Nat)
    (read : ∀ t, (D.code (RootLink.label M t)).val=q t)
    (hp : p∈suppliedTables) (law : TableLaws p)
    (dictionary : ∀ a image, Raw.allowed c a image=true →
      let rel := PhysicalChart.Options.named c q a image
      PhysicalChart.Options.Collision rel ∨ ∃ i, PhysicalChart.Options.Represents p i rel)
    (f : Flag X.val) : ∃ s : Presentation, ambient.r X s.realized :=
  D.presentation_of_pointwise hp law (pointwise_of_dictionary M ho D inj q read dictionary) f

#print axioms pointwise_of_dictionary
#print axioms presentation_of_dictionary
end Census.Geometry.Recovery.SelectorRecovery
