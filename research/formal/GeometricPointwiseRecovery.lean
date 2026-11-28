import GeometricChartCoverRecovery
import OriginalChartLayout

namespace Census.Geometry.Recovery.SelectorRecovery
open Machine EndpointPartition EndpointRegister EndpointClassification

namespace LocalLabels
variable {X : Tiling} {p : Problem} (D : LocalLabels X p)

def agrees (i : Nat) : Prop := ∀ z : State X, active p (D.code z) i=true →
  slot (p.options[i]?.getD default).value (D.code z)=(D.code (rank X 0 z)).val

private theorem separate (law : TableLaws p) {i j} (hi : i<p.options.size) (hj : j<p.options.size)
    (fi : D.agrees i) (fj : D.agrees j) {z : State X}
    (ai : active p (D.code z) i=true) (aj : active p (D.code z) j=true) : i=j := by
  obtain ⟨d,rep⟩ := law.index
  let a := p.options[i]?.getD default
  let b := p.options[j]?.getD default
  have ea : p.options[i]?=some a := by simp [a,hi]
  have eb : p.options[j]?=some b := by simp [b,hj]
  have left := rep i a ea (D.code z) (D.code z).isLt ai
  have right := rep j b eb (D.code z) (D.code z).isLt aj
  have same : slot a.value (D.code z)=slot b.value (D.code z) := (fi z ai).trans (fj z aj).symm
  rw [same] at left
  exact Option.some.inj (left.symm.trans right)

/-- Independent local choices suffice: one chart per named state, agreeing
on its entire domain. Overlapping witnesses necessarily have the same ID. -/
theorem cover_of_pointwise (law : TableLaws p)
    (hit : ∀ z, ∃ i<p.options.size, active p (D.code z) i=true ∧ D.agrees i) :
    ∃ ids, Partition p ids ∧ ids.Nodup ∧ D.Fits ids := by
  classical
  let ids := (List.range p.options.size).filter (fun i => decide (D.agrees i))
  have mem {i} : i∈ids ↔ i<p.options.size ∧ D.agrees i := by simp [ids]
  have nd : ids.Nodup := List.Nodup.filter _ List.nodup_range
  refine ⟨ids,⟨fun i h => (mem.mp h).1,?_⟩,nd,fun i h => (mem.mp h).2⟩
  intro x
  by_cases hx : x<p.n
  · let q : Fin p.n := ⟨x,hx⟩
    obtain ⟨z,hz⟩ := D.onto q
    obtain ⟨i,hi,bit,fit⟩ := hit z
    have val : (D.code z).val=x := congrArg Fin.val hz
    have inside : i∈ids.filter (active p x) := List.mem_filter.mpr ⟨mem.mpr ⟨hi,fit⟩,val ▸ bit⟩
    have eq : (ids.filter (active p x)).Perm [i] := by
      apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
      intro j
      simp only [List.mem_singleton]
      constructor
      · intro hj
        obtain ⟨live,use⟩ := List.mem_filter.mp hj
        obtain ⟨bound,fj⟩ := mem.mp live
        exact D.separate law bound hi fj fit (val.symm ▸ use) bit
      · rintro rfl; exact inside
    rw [List.countP_eq_length_filter,eq.length_eq]
    simp [hx]
  · have absent : ids.countP (active p x)=0 := List.countP_eq_zero.mpr (by
      intro i hi
      cases h : active p x i
      · decide
      · exact (hx (law.bounded i (mem.mp hi).1 x h)).elim)
    simp [hx,absent]

theorem presentation_of_pointwise (hp : p∈suppliedTables) (law : TableLaws p)
    (hit : ∀ z, ∃ i<p.options.size, active p (D.code z) i=true ∧ D.agrees i)
    (f : Flag X.val) : ∃ s : Presentation, ambient.r X s.realized := by
  obtain ⟨ids,part,nd,fit⟩ := D.cover_of_pointwise law hit
  exact D.presentation hp law.layout law.clean part nd fit f

#print axioms cover_of_pointwise
#print axioms presentation_of_pointwise
end LocalLabels
end Census.Geometry.Recovery.SelectorRecovery
