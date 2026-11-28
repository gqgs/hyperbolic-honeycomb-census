import FlagScoreCover
/-! Two finite input formats for the same geometric tangent-cover theorem.
A subdivision tree works for an arbitrary fan. A strict support function
can certify a regular fan with only one covector per maximal cone. -/
namespace Census.FlagStarArithmetic
open Geometry KleinFlagSimplex VertexConeCover
inductive CoverTest {J : Type*} (F : J → Data) (a : Fin 4) : Prop
  | octants (trees : Octants (fun i => normal (F i) a))
  | scores (certificate : ScoreCover F a)

theorem CoverTest.covers {J : Type*} [Finite J] [Nonempty J] {F : J → Data} {a : Fin 4}
    (c : CoverTest F a) (o : Point) (apex : ∀ i (r : Other a), (F i).side r.val o=0)
    (p : Point) : ∃ i, p ∈ tangent (F i) a := by
  cases c with
  | octants t => exact tangentCover F a o apex t p
  | scores s => exact s.covers p

#print axioms CoverTest.covers
end Census.FlagStarArithmetic
