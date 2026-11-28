import ForcedPhysicalCases
import GeometricOriginalLocalMarks
import EndpointRootedQuotient

namespace Census.Geometry.Recovery.ForcedPhysical
open Machine RegisterGauge EndpointLanguage EndpointLanguage.Ten
open SiteSphere.ArchiveLink
variable {X : Tiling} {o : Point}

/-- Compare a physically marked source against the original numerical selector
and its globally developed family at its archived root. -/
private theorem named_congruence {c : Fin 6} (t : Fin 10)
    (D : Model (LocalLinkTables.graph c) (Fin (input t).p.n))
    (hr : D.step=(input t).accept.rank) (ht : D.tag=stateType)
    (m : RootLink.Mark X o (LocalLinkTables.graph c)) (ho : site X.val o) :
    Geometry.ambient.r X (T t) := by
  let I := input t
  let known : Fin I.p.n → State (T t) := namedClass I.hp I.accept I.global.2
  apply congruence m ho D known _ _ 0
  · intro s
    rw [ht]
    exact orbitEquiv_type I.hp I.accept I.global.1 I.global.2 (Quotient.mk _ s)
  · intro r s
    rw [hr]
    exact namedClass_rank I.hp I.accept I.global.1 I.global.2 r s

theorem waterman {X : Tiling} {o : Point} (ho : site X.val o) (h : IsClass X o 4) :
    Geometry.ambient.r X (T 8) := by
  obtain ⟨m⟩ := mark_of_class h
  exact named_congruence 8 watermanModel rfl rfl m ho

theorem alternating {X : Tiling} {o : Point} (ho : site X.val o) (h : IsClass X o 5) :
    Geometry.ambient.r X (T 9) := by
  obtain ⟨m⟩ := mark_of_class h
  exact named_congruence 9 alternatingModel rfl rfl m ho

#print axioms waterman
#print axioms alternating
end Census.Geometry.Recovery.ForcedPhysical
