import GeometricGlobalGraph

/-! Descent of an alternating world-flag orientation to the true full ambient
orbit machine. The physical orientation and its alternating-rank law are
explicit hypotheses in this module. -/
namespace Census.Geometry.Recovery.Machine

def Alternates {F : Type*} (step : Fin 4 → F → F) (color : F → Bool) :=
  ∀ r f, color (step r f) = !(color f)

def Bipartite (X : Tiling) :=
  ∃ color : State X → Bool, Alternates (fun r s => rank X r s) color

private theorem constant_agreement (X : Tiling) {a b : Flag X.val → Bool}
    (ha : Alternates (move (X:=X)) a) (hb : Alternates (move (X:=X)) b)
    (f h : Flag X.val) : (a f=b f) ↔ (a h=b h) := by
  induction flags_connected X f h with
  | rel u v edge =>
    obtain ⟨r,rfl⟩ := edge
    rw [ha r u,hb r u]
    simp
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- The full orbit graph is bipartite precisely when every cell-preserving
ambient symmetry preserves the given alternating orientation on flags. -/
theorem bipartite_iff_preserves (X : Tiling) (color : Flag X.val → Bool)
    (swaps : Alternates (move (X:=X)) color) :
    Bipartite X ↔ ∀ (g : Motion), maps g X.val X.val → ∀ f h : Flag X.val,
      Matches g f h → color f = color h := by
  constructor
  · rintro ⟨c,hc⟩ g m f h matchFlag
    let lifted : Flag X.val → Bool := fun x => c (project x)
    have step : Alternates (move (X:=X)) lifted := by
      intro r x
      exact (congrArg c (projects r x).symm).trans (hc r (project x))
    have eq : lifted f = lifted h := congrArg c (Quotient.sound ⟨g,m,matchFlag⟩)
    have agree := constant_agreement X swaps step f h
    rw [←eq] at agree
    cases h₁ : color f <;> cases h₂ : color h <;> cases h₃ : lifted f <;> simp_all
  · intro sym
    have invariant {f h : Flag X.val} (rel : (flagOrbits X.val).r f h) : color f=color h := by
      obtain ⟨g,m,eq⟩ := rel
      exact sym g m f h eq
    refine ⟨Quotient.lift color (fun _ _ => invariant),?_⟩
    intro r s
    induction s using Quotient.inductionOn with
    | _ f =>
      change Quotient.lift color _ (rank X r (project f)) = !(color f)
      rw [projects]
      exact swaps r f

theorem not_bipartite_iff_reverses (X : Tiling) (color : Flag X.val → Bool)
    (swaps : Alternates (move (X:=X)) color) :
    ¬Bipartite X ↔ ∃ (g : Motion), maps g X.val X.val ∧ ∃ f h : Flag X.val,
      Matches g f h ∧ color f ≠ color h := by
  rw [bipartite_iff_preserves X color swaps]
  push_neg
  rfl

#print axioms bipartite_iff_preserves
#print axioms not_bipartite_iff_reverses
end Census.Geometry.Recovery.Machine
