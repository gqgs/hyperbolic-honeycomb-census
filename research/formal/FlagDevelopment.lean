import FlagWindows
import PanelSymmetry
namespace Census.FlagDevelopment.Models
open Set Geometry EndpointContinuation PanelDevelopment
variable {Q R G : Type*} [Group G] {A : System Q R G} (M : FlagDevelopment.Models A) {q : Q}

theorem contact_move_iff (g : A.returns q) (u v : A.Lift q) (z : Point) :
    z ∈ M.contact u v ↔ M.act g.val z ∈ M.contact (A.reindex q g u) (A.reindex q g v) := by
  refine ⟨M.moveContact g,fun h => ?_⟩
  have back := M.moveContact g⁻¹ h
  change M.act (g.val⁻¹) (M.act g.val z) ∈ M.contact
    ((A.returnAction q) g⁻¹ ((A.returnAction q) g u)) ((A.returnAction q) g⁻¹ ((A.returnAction q) g v)) at back
  simpa using back

def reindex (windows : ∀ u : A.Lift q, M.Window u) (g : A.returns q) : (M.panels windows).Reindex where
  indices := A.reindex q g
  motion := M.motion g.val
  body i x := by
    change x ∈ M.body i ↔ M.act g.val x ∈ M.body (A.reindex q g i)
    rw [M.moveBody,(M.act g.val).injective.mem_set_image]
  contact i j x := M.contact_move_iff g i j x

theorem reached (windows : ∀ u : A.Lift q, M.Window u) (j : A.Lift q) :
    Relation.ReflTransGen (M.panels windows).Joins (A.base q) j := by
  apply Relation.ReflTransGen.mono _ (A.reached_by_ranks q j)
  rintro u _ ⟨r,rfl⟩
  obtain ⟨z,hz⟩ := M.sideNonempty r u
  exact ⟨z,M.sideInside r u hz,Relation.ReflTransGen.single ⟨r,rfl,hz⟩⟩

/-- The full developing homeomorphism for reachable group-valued frames.
Closed walks supply the genuine equivariant symmetries and finite
representatives. Residue windows control all same-point galleries. -/
noncomputable def development [Finite Q] (windows : ∀ u : A.Lift q, M.Window u)
    (stars : (M.panels windows).LocalStars) (x : M.body (A.base q)) :
    (M.panels windows).Space ≃ₜ Point := by
  let K := (A.finiteRepresentatives q).choose
  have reps := (A.finiteRepresentatives q).choose_spec
  exact (M.panels windows).global (A.base q) x M.connectedBody (M.reached windows) stars K reps.1
    (fun j => by obtain ⟨i,hi,g,e⟩ := reps.2 j; exact ⟨i,hi,M.reindex windows g,e⟩)

theorem development_apply [Finite Q] (windows : ∀ u : A.Lift q, M.Window u)
    (stars : (M.panels windows).LocalStars) (x : M.body (A.base q)) (y : (M.panels windows).Space) :
    M.development windows stars x y = (M.panels windows).develop y := rfl

/-- A global coincidence is now equivalent to a gallery at that exact
point. This is an output of the developing theorem. -/
theorem samePoint [Finite Q] (windows : ∀ u : A.Lift q, M.Window u)
    (stars : (M.panels windows).LocalStars) (x : M.body (A.base q)) {i j : A.Lift q}
    {y : M.body i} {z : M.body j} :
    y.val=z.val ↔ y.val=z.val ∧ y.val ∈ M.contact i j := by
  refine ⟨fun eq => (M.panels windows).same.mp ?_,And.left⟩
  apply (M.development windows stars x).injective
  simpa only [development_apply,Panels.at_inc] using eq

theorem cover [Finite Q] (windows : ∀ u : A.Lift q, M.Window u)
    (stars : (M.panels windows).LocalStars) (base : M.body (A.base q)) (x : Point) :
    ∃ u : A.Lift q, x ∈ M.body u := by
  obtain ⟨z,h⟩ := (M.development windows stars base).surjective x
  induction z using Quotient.inductionOn with | _ z =>
    obtain ⟨i,y⟩ := z
    exact ⟨i,h ▸ y.property⟩

theorem locallyFinite [Finite Q] (windows : ∀ u : A.Lift q, M.Window u)
    (stars : (M.panels windows).LocalStars) (x : M.body (A.base q)) :
    LocallyFinite (fun u : A.Lift q => M.body u) :=
  (M.panels windows).locallyFiniteOf (M.development windows stars x) (M.development_apply _ _ _)

#print axioms cover
#print axioms locallyFinite
#print axioms development
#print axioms samePoint
end Census.FlagDevelopment.Models
