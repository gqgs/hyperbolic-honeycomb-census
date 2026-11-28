import LocalQuotientMark
import LocalQuotientOriginal
import LocalLinkSubgroups

namespace Census.LocalQuotient
open LocalLinkTables Geometry Geometry.Recovery Geometry.Recovery.Machine
open Geometry.Recovery.SelectorRecovery

/-- For an actual site marked by any of the four ordinary link graphs, the
true ambient stabilizer chooses a literal original table. The returned label is
bijective on ambient flag states and evaluates explicitly on every site flag. -/
theorem marked_ordinary (c : Fin 4) {X : Tiling} {o : Point}
    (M : RootLink.Mark X o (graph (archive c))) (ho : site X.val o) :
    ∃ j : Fin (subsets (archive c)).length,
      let m := (subsets (archive c)).get j
      ∃ D : Certificate (archive c) m (original c j), ∃ T : LocalLabels X (original c j),
        (∀ i : Fin (LocalLinkTables.order (archive c)), m.testBit i.val=true ↔ symmetry (archive c) i∈RootLink.ambient M) ∧
        Function.Bijective T.code ∧ (∀ x, T.code (RootLink.label M x)=D.label x) ∧
        ∀ x, (D.label x).val=(quotientData c j).code x := by
  obtain ⟨m,hm,exactMask⟩ := subgroup_masks c (RootLink.ambient M) (RootLink.ambient_le M)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
  obtain ⟨D,raw⟩ := indexed_exact c j
  have useMask : ContainsAmbient M ((subsets (archive c)).get j) := by
    intro a ha
    obtain ⟨i,e,_⟩ := (automorphism_list (archive c) a).mp (RootLink.ambient_le M ha)
    exact ⟨i,(exactMask i).mpr (by change symmetry (archive c) i ∈ RootLink.ambient M; rw [e]; exact ha),fun x => (congrArg (fun z : Equiv.Perm LocalLinkTables.Flag => z x) e).symm⟩
  obtain ⟨T,hT⟩ := mark_descent M ho D useMask
  refine ⟨j,D,T,exactMask,⟨label_injective M ho D T hT ?_,T.onto⟩,hT,raw⟩
  intro i hi
  exact ⟨symmetry (archive c) i,(exactMask i).mp hi,fun _ => rfl⟩

#print axioms marked_ordinary
end Census.LocalQuotient
