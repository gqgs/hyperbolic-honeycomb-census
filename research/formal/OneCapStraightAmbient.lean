import OneCapCoarseSites

/-! A length-two straight continuation of two model edges is intrinsic
to the family of model cells in the Klein ball. If both consecutive
edges have cosh length 8, equality of the outer cosh square to 127²
tests equality in the distance triangle inequality at their join. -/
namespace Census.OneCap.Straight
open Geometry Coarse Set

def Adjacent (X : Family) (x y : Point) :=
  coshSq x y = 64 ∧ ∃ A ∈ X, ∃ k : Kind, corner k A x ∧ corner k A y

/-- Continue an edge from x through y to a third vertex. -/
def Extends (X : Family) (x y : Point) :=
  ∃ z, Adjacent X y z ∧ coshSq x z = 16129

def rootBalanced (X : Family) := ∀ y, Adjacent X origin y → (Extends X origin y ↔ Extends X y origin)

def Balanced (X : Family) := ∀ x y, Adjacent X x y → (Extends X x y ↔ Extends X y x)

theorem adjacent_symm {X : Family} {x y : Point} (h : Adjacent X x y) : Adjacent X y x := by
  obtain ⟨d,A,mem,k,hx,hy⟩ := h
  refine ⟨?_ ,A,mem,k,hy,hx⟩
  rw [← d]
  simp [coshSq,V.dot,mul_comm]

theorem adjacent_forward {X Y : Family} {g : Motion} (h : maps g X Y) {x y : Point}
    (a : Adjacent X x y) : Adjacent Y (g.toEquiv x) (g.toEquiv y) := by
  obtain ⟨d,A,mem,k,hx,hy⟩ := a
  exact ⟨(g.metric x y).trans d,g.toEquiv '' A,(h _).mp mem,k,corner_transport hx,corner_transport hy⟩

theorem adjacent_iff {X Y : Family} {g : Motion} (h : maps g X Y) (x y : Point) :
    Adjacent Y (g.toEquiv x) (g.toEquiv y) ↔ Adjacent X x y := by
  constructor
  · intro ha
    simpa only [Motion.inv,Equiv.symm_apply_apply] using adjacent_forward (maps_inv h) ha
  · exact adjacent_forward h

theorem extends_forward {X Y : Family} {g : Motion} (h : maps g X Y) {x y : Point}
    (a : Extends X x y) : Extends Y (g.toEquiv x) (g.toEquiv y) := by
  obtain ⟨z,az,dist⟩ := a
  exact ⟨g.toEquiv z,adjacent_forward h az,(g.metric x z).trans dist⟩

theorem extends_iff {X Y : Family} {g : Motion} (h : maps g X Y) (x y : Point) :
    Extends Y (g.toEquiv x) (g.toEquiv y) ↔ Extends X x y := by
  constructor
  · intro ha
    simpa only [Motion.inv,Equiv.symm_apply_apply] using extends_forward (maps_inv h) ha
  · exact extends_forward h

theorem all_edges {e : Fin 2} (assembly : Assembles e 0) (root : rootBalanced (family e 0)) :
    Balanced (family e 0) := by
  intro x y xy
  obtain ⟨A,ha,k,cx,_⟩ := xy.2
  obtain ⟨g,gx⟩ := site_orbit e assembly ⟨A,ha,k,cx⟩
  let f := (models e).motion g.val
  have map : maps f (family e 0) (family e 0) := return_maps g
  let z := f.toEquiv.symm y
  have zy : f.toEquiv z = y := f.toEquiv.apply_symm_apply _
  have fromRoot : Adjacent (family e 0) origin z := (adjacent_iff map _ _).mp (by
    change Adjacent _ (g.val.val origin) (f.toEquiv z)
    rw [gx,zy]
    exact xy)
  have here := ((extends_iff map origin z).trans (root z fromRoot)).trans (extends_iff map z origin).symm
  change Extends _ (g.val.val origin) (f.toEquiv z) ↔ Extends _ (f.toEquiv z) (g.val.val origin) at here
  rwa [gx,zy] at here

theorem balance_transport {X Y : Family} {g : Motion} (map : maps g X Y) (balance : Balanced X) : Balanced Y := by
  intro x y h
  obtain ⟨a,rfl⟩ := g.toEquiv.surjective x
  obtain ⟨b,rfl⟩ := g.toEquiv.surjective y
  exact ((extends_iff map _ _).trans (balance a b ((adjacent_iff map a b).mp h))).trans (extends_iff map b a).symm

theorem obstruction (assembly : Assembles 0 0) (first : rootBalanced (family 0 0))
    (second : ¬ rootBalanced (family 1 0)) : ¬ ∃ g : Motion, maps g (family 0 0) (family 1 0) := by
  rintro ⟨g,map⟩
  exact second ((balance_transport map (all_edges assembly first)) origin)

#print axioms obstruction
end Census.OneCap.Straight
