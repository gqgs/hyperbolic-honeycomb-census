import GeometricOrbitMachine
import GeometricLinkAction

/-! Actual charts between the entire flags around two directed edges at one
site. Crossing the physical edge and returning its other endpoint to the
chosen site uses one ambient symmetry for the whole fan. -/
namespace Census.Geometry.Recovery.EdgeFan
open Machine
variable {X : Tiling} {o y o' y' : Point}

abbrev Fiber (X : Tiling) (o y : Point) :=
  {f : Flag X.val // f.x=o ∧ f.neighbor 0=y}

noncomputable def reverseEdge : Fiber X o y ≃ Fiber X y o where
  toFun f := ⟨Edge.next f.val,(Edge.across f.val).root.trans f.property.2,
    (Edge.across f.val).head.trans f.property.1⟩
  invFun f := ⟨Edge.next f.val,(Edge.across f.val).root.trans f.property.2,
    (Edge.across f.val).head.trans f.property.1⟩
  left_inv f := Subtype.ext (Edge.involution f.val)
  right_inv f := Subtype.ext (Edge.involution f.val)

private theorem ext_flag {A : Family} {a b : Flag A} (k : a.kind=b.kind) (c : a.cell=b.cell)
    (x : a.x=b.x) (n : ∀ i,a.neighbor i=b.neighbor i) : a=b := by
  have := funext n
  cases a; cases b; congr

def relocate (g : Motion) (m : maps g X.val X.val) (ho : g.toEquiv o=o') (hy : g.toEquiv y=y') :
    Fiber X o y ≃ Fiber X o' y' where
  toFun f := ⟨mapsFlag g m f.val,(congrArg g.toEquiv f.property.1).trans ho,
    (congrArg g.toEquiv f.property.2).trans hy⟩
  invFun f := ⟨mapsFlag g.inv (maps_inv m) f.val,
    (congrArg g.toEquiv.symm (f.property.1.trans ho.symm)).trans (g.toEquiv.symm_apply_apply o),
    (congrArg g.toEquiv.symm (f.property.2.trans hy.symm)).trans (g.toEquiv.symm_apply_apply y)⟩
  left_inv f := Subtype.ext (ext_flag rfl (g.toEquiv.symm_image_image _) (g.toEquiv.symm_apply_apply _)
    (fun _ => g.toEquiv.symm_apply_apply _))
  right_inv f := Subtype.ext (ext_flag rfl (g.toEquiv.image_symm_image _) (g.toEquiv.apply_symm_apply _)
    (fun _ => g.toEquiv.apply_symm_apply _))

noncomputable def fanStep (r : Fin 2) (f : Fiber X o y) : Fiber X o y :=
  Fin.cases
    (⟨reorder (Equiv.swap 1 2) f.val,f.property.1,by
      change f.val.neighbor ((Equiv.swap 1 2) 0)=y
      simpa using f.property.2⟩ : Fiber X o y)
    (fun _ => ⟨FacetRank.next f.val,(FacetRank.step f.val).root.trans f.property.1,
      (FacetRank.step f.val).first.trans f.property.2⟩) r

/-- The two edge-fan moves are the changes of face order within a cell
and passage to the adjacent cell on the selected face. A chart has to work
on every incident flag under both moves. -/
structure Chart (X : Tiling) (o y z : Point) where
  flags : Fiber X o y ≃ Fiber X o z
  moves : ∀ r f, flags (fanStep r f)=fanStep r (flags f)
  tags : ∀ f, flagType (flags f).val=flagType f.val
  endpoint : ∀ f, project (X:=X) (flags f).val=rank X 0 (project f.val)

noncomputable def fromMotion (g : Motion) (m : maps g X.val X.val) (atO : g.toEquiv y=o) :
    Chart X o y (g.toEquiv o) where
  flags := reverseEdge.trans (relocate g m atO rfl)
  moves r f := by
    apply Subtype.ext
    fin_cases r
    · exact (congrArg (mapsFlag g m) (commute02 f.val)).trans (mapped_reorder g m _ _)
    · exact (congrArg (mapsFlag g m) (commute03 f.val).symm).trans (FacetRank.equivariant g m _).symm
  tags f := (type_invariant (g:=g) (f:=Edge.next f.val) (h:=mapsFlag g m (Edge.next f.val))
    (fun _ => rfl)).symm.trans (zero_type f.val)
  endpoint f := (Quotient.sound (show (flagOrbits X.val).r (Edge.next f.val) (mapsFlag g m (Edge.next f.val)) from
    ⟨g,m,rfl,rfl,rfl,fun _ => rfl⟩)).symm

theorem chart_exists (f : Fiber X o y) : ∃ z, Nonempty (Chart X o y z) := by
  have source : site X.val y := f.property.2 ▸ (show site X.val (f.val.neighbor 0) from
    ⟨f.val.cell,f.val.memberX,f.val.kind,Edge.edge_corner f.val 0⟩)
  have target : site X.val o := f.property.1 ▸ f.val.isSite
  obtain ⟨g,m,h⟩ := X.property.vertexTransitive y source o target
  exact ⟨g.toEquiv o,⟨fromMotion g m h⟩⟩

/-- Adding all inverse pairs to the chart gives one single-valued
restriction of the intrinsic endpoint involution, even when the source and
image edge orbits coincide. -/
def pairs (C : Chart X o y y') (u v : State X) : Prop := ∃ f : Fiber X o y,
  (project f.val=u ∧ project (C.flags f).val=v) ∨ (project f.val=v ∧ project (C.flags f).val=u)

theorem pairs_rank (C : Chart X o y y') {u v : State X} (h : pairs C u v) : rank X 0 u=v := by
  obtain ⟨f,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact (C.endpoint f).symm
  · rw [C.endpoint,involutive]

theorem pairs_functional (C : Chart X o y y') {u v w : State X}
    (h : pairs C u v) (k : pairs C u w) : v=w := (pairs_rank C h).symm.trans (pairs_rank C k)

#print axioms fromMotion
#print axioms chart_exists
#print axioms pairs_functional
end Census.Geometry.Recovery.EdgeFan
