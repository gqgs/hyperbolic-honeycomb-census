import P25ForestUpper

/-! The independently paged RUP table can discharge the explicit signed premises
by an order-independent equality of literal masks for each referenced global ID. -/
namespace Census.TrivialForest.P25
open BitRup.Sparse

def Aligned (raw : Nat → List Nat) (limit : Nat) : Prop :=
  ∀ f, Uses f → f.id < limit ∧ bits (raw f.id) = bits f.row

theorem upper_of_global {raw : Nat → List Nat} {limit : Nat}
    (universal : TrivialUpperTree.Universal p2_5 raw limit)
    (alignment : Aligned raw limit) : (fullSolutions p2_5).length ≤ 31912 := by
  apply upper
  intro f used ids hs
  obtain ⟨small,equal⟩ := alignment f used
  apply (sat_bits _ _).mp
  rw [←equal]
  exact (sat_bits _ _).mpr (universal ids hs f.id small)

#print axioms upper_of_global
end Census.TrivialForest.P25
