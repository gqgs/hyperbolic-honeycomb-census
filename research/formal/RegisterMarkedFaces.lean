import RegisterMarkGeometry
import RegisterGaugeFaces

/-! An injective development identifies all same-point contacts. This gives
the common face formula for every marked endpoint, independently of how its
omitted-rank graphs were certified. -/
namespace Census.RegisterMarks
open Set Geometry RegisterGauge EndpointRegister FlagDevelopment.Models
variable {p : Problem} {e : Nat} {hp : p ∈ suppliedTables} {a : Accepted p e} {q : Fin p.n}

/-- The closed reached flags meet in the hull of their shared equal-rank corners. -/
def FaceToFace (hp : p ∈ suppliedTables) (a : Accepted p e) (q : Fin p.n) : Prop :=
  ∀ i j : (system hp a).Lift q,
    (models hp a).body i ∩ (models hp a).body j =
      Projective.hull ((ranked hp a).corner i '' {r | (ranked hp a).corner i r = (ranked hp a).corner j r})

theorem Develops.faceToFace (dev : Develops hp a q) : FaceToFace hp a q := by
  obtain ⟨windows,h,develop,_,_⟩ := dev
  let P := (models hp a).panels windows
  apply common_face_of_contacts hp a q windows
  intro i j x inside
  have eq : P.inc i ⟨x,inside.1⟩ = P.inc j ⟨x,inside.2⟩ := by
    apply h.injective
    exact (develop (P.inc i ⟨x,inside.1⟩)).trans (develop (P.inc j ⟨x,inside.2⟩)).symm
  exact (P.same.mp eq).2

/-- Rooted graph maps at every state and every omitted rank suffice. The
maps can be composed from smaller quotient graphs and may repeat a target. -/
theorem develops_of_located {lib : Fin 17 → Graph}
    (geo : ∀ t, GeometryOf (lib t))
    (loc : ∀ (k : Fin 4) (s : Fin p.n), Located a lib k s) :
    Develops hp a q := by
  let b := fun s k => atLocated hp (loc k s) (geo _)
  let D : FullMarking hp a (fun s k => (lib (loc k s).t).Row) :=
    ⟨fun s k => (b s k).entry,fun s k => (b s k).root,fun s k => (b s k).mark,fun s k => (b s k).hit⟩
  exact ⟨D.windows q,D.development q⟩

#print axioms Develops.faceToFace
#print axioms develops_of_located
end Census.RegisterMarks
