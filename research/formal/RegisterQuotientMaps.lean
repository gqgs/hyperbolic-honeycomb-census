import RegisterMarkVerifier

/-! Rank-preserving and tag-preserving surjections between finite colored
omitted-rank graphs. Images and one preimage per target row are checked. -/
namespace Census.RegisterMarks
structure Projection (g h : Graph) where
  omitted : g.omitted = h.omitted
  row : g.Row → h.Row
  onto : Function.Surjective row
  tags : ∀ i, slot h.tags (row i).val = slot g.tags i.val
  edge : ∀ i r, r ≠ g.omitted → row (g.next i r) = h.next (row i) r

def imageRow (g h : Graph) (image : Nat) (i : g.Row) : h.Row :=
  Fin.ofNat _ (slot image i.val)

def mapOK (g h : Graph) (image sectionWord : Nat) : Bool := decide (
  g.omitted = h.omitted ∧ (∀ i : g.Row, slot image i.val < h.last+1 ∧
    slot h.tags (imageRow g h image i).val = slot g.tags i.val ∧
    ∀ r, r ≠ g.omitted → imageRow g h image (g.next i r) = h.next (imageRow g h image i) r) ∧
  ∀ j : h.Row, slot sectionWord j.val < g.last+1 ∧
    imageRow g h image (Fin.ofNat _ (slot sectionWord j.val)) = j)

def projection {g h : Graph} {image sectionWord : Nat}
    (ok : mapOK g h image sectionWord = true) : Projection g h := by
  have data := of_decide_eq_true (show decide _ = true from ok)
  exact ⟨data.1,imageRow g h image,fun j => ⟨_,(data.2.2 j).2⟩,
    fun i => (data.2.1 i).2.1,fun i => (data.2.1 i).2.2⟩

#print axioms projection
end Census.RegisterMarks
