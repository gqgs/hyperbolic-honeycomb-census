import RegisterMarkMeaning
import RegisterTemplateDevelopment

/-! Connect a reflected marking to physical gauge templates. The numerical
entry and its two graph identifications are shared across every target. -/
namespace Census.RegisterMarks
open RegisterGauge EndpointRegister Geometry FlagDevelopment.Models
set_option maxHeartbeats 0

structure GeometryOf (g : Graph) where
  entry : Entry g.omitted g.Row
  tags : ∀ i, entry.tag i = Fin.ofNat 7 (slot g.tags i.val)
  steps : ∀ i r, entry.step i r = g.next i r

variable {p : Problem} {e : Nat} {lib : Fin 17 → Graph}

structure Based (hp : p ∈ suppliedTables) (a : Accepted p e) (k : Fin 4) (q : Fin p.n) (I : Type*) where
  entry : Entry k I
  root : I
  mark : (entry.template hp a root).Marking
  hit : mark.state root = q

noncomputable def atLocated (hp : p ∈ suppliedTables) {a : Accepted p e} {k : Fin 4} {q : Fin p.n}
    (loc : Located a lib k q) (geo : GeometryOf (lib loc.t)) :
    Based hp a k q (lib loc.t).Row := by
  rcases loc with ⟨t,skipEq,st,i,hit,obs,step⟩
  subst k
  refine ⟨geo.entry,i,⟨st,?_,?_⟩,hit⟩
  · intro j
    exact (obs j).trans (geo.tags j).symm
  · intro j r hr
    change st (geo.entry.step j r) = a.rank r (st j)
    rw [geo.steps]
    exact step j r hr

noncomputable def fullMarking {w : Witness} (hp : p ∈ suppliedTables) (a : Accepted p w.endpoint)
    (pass : passes lib p w = true) (geo : ∀ t, GeometryOf (lib t)) :
    FullMarking hp a (fun s k => (lib (locate pass a k s).t).Row) :=
  let b := fun s k => atLocated hp (locate pass a k s) (geo _)
  ⟨fun s k => (b s k).entry,fun s k => (b s k).root,fun s k => (b s k).mark,fun s k => (b s k).hit⟩

def Develops (hp : p ∈ suppliedTables) (a : Accepted p e) (q : Fin p.n) : Prop :=
  ∃ W : ∀ i : (system hp a).Lift q, (models hp a).Window i,
    let P := (models hp a).panels W
    ∃ h : P.Space ≃ₜ Point, (∀ z, h z = P.develop z) ∧ LocallyFinite P.body ∧
      ∀ z, ∃ i : (system hp a).Lift q, z ∈ (models hp a).body i

theorem develops_of_pass {w : Witness} (hp : p ∈ suppliedTables) (a : Accepted p w.endpoint)
    (pass : passes lib p w = true) (geo : ∀ t, GeometryOf (lib t)) (q : Fin p.n) : Develops hp a q :=
  ⟨(fullMarking hp a pass geo).windows q,(fullMarking hp a pass geo).development q⟩

#print axioms develops_of_pass
end Census.RegisterMarks
