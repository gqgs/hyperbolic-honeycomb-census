import OneCapStraightBalance
import OneCapTiling

/-! Distinct global extensions with the same prescribed one-cap site link.
The obstruction is invariant under all ambient Klein motions. -/
namespace Census.OneCap
open Geometry

theorem inequivalent : ¬ ∃ g : Motion, maps g (Coarse.family 0 0) (Coarse.family 1 0) :=
  Straight.obstruction (Bulk.coarseAssemblesOfPackets Bulk.packet (fun _ _ => rfl) 0 0)
    (Straight.balance_zero (origin_star 0)) (Straight.unbalance_one (origin_star 1))

/-- Every geometric site of endpoint zero has zero incident edges extending
at exactly one end. Every site of endpoint one has exactly six. -/
theorem asymmetric_counts (e : Fin 2) {x : Point} (hx : site (Coarse.family e 0) x) :
    Nonempty ({y : Point // Straight.Adjacent (Coarse.family e 0) x y ∧
      ¬ (Straight.Extends (Coarse.family e 0) x y ↔ Straight.Extends (Coarse.family e 0) y x)} ≃
      Fin (if e=0 then 0 else 6)) := by
  let X := Coarse.family e 0
  have assembly := Bulk.coarseAssemblesOfPackets Bulk.packet (fun _ _ => rfl) e 0
  obtain ⟨g,rfl⟩ := Coarse.site_orbit e assembly hx
  let m := (models e).motion g.val
  let P (p : Point) := Straight.Adjacent X (m.toEquiv origin) p ∧
    ¬ (Straight.Extends X (m.toEquiv origin) p ↔ Straight.Extends X p (m.toEquiv origin))
  have map : maps m X X := Coarse.return_maps g
  have iffAt (p : Point) : Straight.Asymmetric X p ↔ P (m.toEquiv p) := by
    simp only [P,Straight.Asymmetric,Straight.adjacent_iff map,Straight.extends_iff map]
  let move : {p : Point // Straight.Asymmetric X p} ≃ {p : Point // P p} :=
    Equiv.subtypeEquiv m.toEquiv iffAt
  exact ⟨move.symm.trans (Straight.asymmetric_incidence e (origin_star e)).some⟩

theorem distinct_classes : Quotient.mk ambient (tiling 0) ≠ Quotient.mk ambient (tiling 1) :=
  fun same => inequivalent (Quotient.exact same)

#print axioms asymmetric_counts
#print axioms inequivalent
#print axioms distinct_classes
end Census.OneCap
