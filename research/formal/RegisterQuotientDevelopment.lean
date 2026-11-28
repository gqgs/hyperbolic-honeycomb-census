import RegisterQuotientMaps
import RegisterMarkedFaces

/-! An occurrence maps a smaller dictionary graph into a particular
accepted endpoint. Surjectivity of the template projection supplies a
physical base flag over every flag in the occurrence. -/
namespace Census.RegisterMarks
open EndpointRegister RegisterGauge
variable {p : Problem} {e : Nat} {a : Accepted p e} {lib : Fin 17 → Graph}

structure Occurrence (a : Accepted p e) (h : Graph) where
  state : h.Row → Fin p.n
  tag : ∀ j, stateType (state j) = Fin.ofNat 7 (slot h.tags j.val)
  edge : ∀ j r, r ≠ h.omitted → state (h.next j r) = a.rank r (state j)

noncomputable def locateOccurrence {t : Fin 17} {h : Graph}
    (L : Projection (lib t) h) (O : Occurrence a h) (j : h.Row) :
    Located a lib h.omitted (O.state j) := by
  let i := (L.onto j).choose
  have hit : L.row i = j := (L.onto j).choose_spec
  refine ⟨t,L.omitted,O.state ∘ L.row,i,congrArg O.state hit,?_,?_⟩
  · intro v
    exact (O.tag _).trans (congrArg (Fin.ofNat 7) (L.tags v))
  · intro v r hr
    have ne : r ≠ (lib t).omitted := fun eq => hr (eq.trans L.omitted)
    exact (congrArg O.state (L.edge v r ne)).trans (O.edge _ _ hr)

#print axioms locateOccurrence
end Census.RegisterMarks
