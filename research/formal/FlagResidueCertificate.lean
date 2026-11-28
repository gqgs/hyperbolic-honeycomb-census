import FlagRankTables

/-! A finite residue automaton can be expressed in its own coordinate frame.
Its rows need not be reached from the chosen base flag.  At an arbitrary
reached flag choose a row with the right state, translate its entire table
on the left, and retain only labels that actually belong to the lift. -/
namespace Census.EndpointContinuation.System
open Set
variable {Q R G : Type*} [Group G] (A : EndpointContinuation.System Q R G)

/-- Each row has a state and a full frame. Different connected components
may use independent coordinate origins. A rank omitted by this table
requires no transition check. The indexing type will be finite. -/
structure ResidueAtlas (k : R) (I : Type*) where
  state : I → Q
  frame : I → G
  covers : Function.Surjective state
  next : I → R → I
  target : ∀ i r, r ≠ k → state (next i r) = A.next r (state i)
  product : ∀ i r, r ≠ k → frame (next i r) = frame i * A.shift r (state i)

namespace ResidueAtlas
variable {A} {k : R} {I : Type*} (T : A.ResidueAtlas k I) {q : Q}
open FlagDevelopment.Models

/-- Transport a finite component table to any lift. This is insensitive to
duplicate rows or rows belonging to a different component of the atlas. -/
noncomputable def table [Finite I] (u : A.Lift q) : RankTable u k := by
  classical
  let i := (T.covers u.val.1).choose
  have hi : T.state i = u.val.1 := (T.covers u.val.1).choose_spec
  let g := u.val.2 * (T.frame i)⁻¹
  let row (j : I) : Q × G := (T.state j,g * T.frame j)
  let S := (Subtype.val : A.Lift q → Q × G) ⁻¹' Set.range row
  have finite : S.Finite :=
    (Set.finite_range row).preimage Subtype.val_injective.injOn
  refine ⟨finite.toFinset,finite.mem_toFinset.mpr ⟨i,?_⟩,?_⟩
  · exact Prod.ext hi (by simp [row,g,mul_assoc])
  · intro v hv r hr
    obtain ⟨j,hj⟩ := finite.mem_toFinset.mp hv
    apply finite.mem_toFinset.mpr
    refine ⟨T.next j r,?_⟩
    change row (T.next j r) = A.step r v.val
    rw [← hj]
    exact Prod.ext (T.target j r hr) (by simp [row,step,T.product j r hr,mul_assoc])

end ResidueAtlas
#print axioms ResidueAtlas.table
end Census.EndpointContinuation.System

namespace Census.FlagDevelopment.Models
open Set Geometry EndpointContinuation
variable {Q R G : Type*} [Group G] {A : System Q R G} (M : FlagDevelopment.Models A)

/-- Finite row atlases suffice at every lifted label, independently of base
state. In particular no word-to-base certificates or chosen gallery words
are required as inputs to the topological gluing. -/
noncomputable def atlasWindows [Finite R] {I : R → Type*} [∀ k, Finite (I k)]
    (T : ∀ k, A.ResidueAtlas k (I k)) (ridge : M.RidgeMatch)
    (empty : ∀ p, ∀ z ∈ M.proto p, ∃ r, z ∉ M.facet r p)
    (q : Q) (u : A.Lift q) : M.Window u :=
  M.vertexWindow (M.preserves_of_ridges ridge) u (M.noCommonSide empty u)
    (fun k => ((T k).table u).finiteResidue)

#print axioms atlasWindows
end Census.FlagDevelopment.Models
