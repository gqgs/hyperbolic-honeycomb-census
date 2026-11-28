import OneCapComponentPacket

/-! Exact handoff between checked per-component data and the two
accepted endpoint models. All group actions here use the actual projective
motion attached to the p0_0 register. -/
namespace Census.OneCap
open Geometry Set EndpointContinuation FlagDevelopment.Models FlagVertexStars

/-- The same actual return-gallery windows are used for every choice of
certificate packets and component indexing. -/
noncomputable def certifiedWindows (e : Fin 2) (q : Fin 56) :=
  (models e).atlasWindows (rankAtlas e) (ridgeMatch e) (noCommon e) q

theorem developmentFromPackets (e : Fin 2) (q : Fin 56)
    {J : Fin 56 → Fin 4 → Type*} [∀ p a, Finite (J p a)]
    (packets : ∀ p a, ResidueGeo.Packet e a (J p a)) (rows : ∀ p a, J p a)
    (coversStates : ∀ p a, ResidueData.state ((packets p a).embed (rows p a)) = p) :
    let P := (models e).panels (certifiedWindows e q)
    ∃ h : P.Space ≃ₜ Point, (∀ z, h z = P.develop z) ∧ LocallyFinite P.body ∧
      ∀ z, ∃ i : (system e).Lift q, z ∈ (models e).body i := by
  let seed : (models e).body ((system e).base q) := ⟨vertex q 0,by
    change vertex q 0 ∈ (models e).act 1 '' (simplex q).body
    exact ⟨_,(simplex q).point_mem (validSimplex q) _,rfl⟩⟩
  exact fromComponents (certifiedWindows e q) ((models e).preserves_of_ridges (ridgeMatch e))
    (noCommon e) (fun p a => (packets p a).component) rows coversStates seed

#print axioms developmentFromPackets
end Census.OneCap
