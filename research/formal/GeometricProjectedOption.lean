import GeometricPointwiseRecovery
import GeometricEndpointFan

namespace Census.Geometry.Recovery.SelectorRecovery.LocalLabels
open Machine EndpointPartition EdgeFan
variable {X : Tiling} {p : Problem} {o y v : Point} (D : LocalLabels X p)

/-- The original numbered pairs observed on a whole actual edge fan and
their reciprocals. Keeping both directions handles a self-paired edge orbit. -/
def imagePairs (C : Chart X o y v) (a b : Nat) : Prop :=
  ∃ u w : State X, (D.code u).val=a ∧ (D.code w).val=b ∧ pairs C u w

private theorem singleton_target (inj : Function.Injective D.code) (C : Chart X o y v)
    {u : State X} {b : Nat} (h : D.imagePairs C (D.code u).val b) : b=(D.code (rank X 0 u)).val := by
  obtain ⟨u',w,e,eq,rel⟩ := h
  have uu : u'=u := inj (Fin.ext e)
  subst u'
  exact eq.symm.trans (congrArg (fun t => (D.code t).val) (pairs_rank C rel).symm)

/-- A finite chart certificate may reject a projected map for a repeated
source lane with different targets. Such a collision cannot arise from an
actual edge fan under bijective numbering. The alternative gives an original
option that agrees with the physical endpoint on its whole packed domain. -/
theorem option_of_chart (inj : Function.Injective D.code) (C : Chart X o y v) (f : Fiber X o y)
    (checked :
      (∃ a b b', D.imagePairs C a b ∧ D.imagePairs C a b' ∧ b≠b') ∨
      ∃ i<p.options.size, ∀ a b, D.imagePairs C a b ↔ active p a i=true ∧
        slot (p.options[i]?.getD default).value a=b) :
    ∃ i<p.options.size, active p (D.code (project f.val)) i=true ∧ D.agrees i := by
  rcases checked with bad|⟨i,hi,rep⟩
  · obtain ⟨a,b,b',h,h',ne⟩ := bad
    have duplicate := h
    obtain ⟨u,w,ha,_,_⟩ := duplicate
    subst a
    exact (ne ((D.singleton_target inj C h).trans (D.singleton_target inj C h').symm)).elim
  · have hits : D.imagePairs C (D.code (project f.val)) (D.code (project (C.flags f).val)) :=
      ⟨_,_,rfl,rfl,f,Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨i,hi,((rep _ _).mp hits).1,?_⟩
    intro u live
    exact D.singleton_target inj C ((rep _ _).mpr ⟨live,rfl⟩)

#print axioms option_of_chart
end Census.Geometry.Recovery.SelectorRecovery.LocalLabels
