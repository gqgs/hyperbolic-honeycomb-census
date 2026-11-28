import MirrorAtlas
import ResidueFanFourCap
namespace Census.FourCap
open Geometry Set

noncomputable def system : MirrorDevelopment.System (Fin 6) := ⟨gap,mirror,continuousGap,wallFix⟩
noncomputable def root : system.body := ⟨origin,by
  change ∀ i, 0 ≤ gap i origin
  intro i
  fin_cases i <;> simp [gap,origin]⟩
instance : PreconnectedSpace system.atlas.body := isPreconnected_iff_preconnectedSpace.mp preconnected_chamber
theorem compactBody : IsCompact system.atlas.body := compact_chamber
theorem data : system.atlas.LocalData :=
  system.localData (fun _ hp => residue_finite hp) energy
    (fun _ _ _ h _ hz => energy_decreases h hz)
    (fun _ hp _ hg _ hy hz => residue_return hp hg hy hz)
theorem labels : system.atlas.ConnectedLabels := system.joins wall_nonempty

/-- The actual coset-glued chamber space, with its prescribed developing map. -/
noncomputable def development : system.atlas.Space ≃ₜ Point :=
  system.atlas.global root compactBody data labels
theorem equality {g h : system.G} {p q : system.body} :
    g.val p.val = h.val q.val ↔ p=q ∧ (g⁻¹*h).val ∈ residue p.val :=
  system.atlas.fundamental root compactBody data labels
theorem cover (x : Point) : ∃ g : system.G, ∃ p : system.body, g.val p.val = x :=
  system.atlas.chamberCover root compactBody data labels x
theorem discreteChambers : LocallyFinite (fun g : system.G => g.val '' chamber) :=
  system.atlas.locallyFinite root compactBody data labels

#print axioms development
#print axioms equality
#print axioms cover
#print axioms discreteChambers
end Census.FourCap
