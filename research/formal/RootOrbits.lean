import Geometry
namespace Census.Geometry

/-- Restrict any orbit relation to the fiber over one site. -/
def atRoot {F P : Type*} (r : Setoid F) (base : F → P) (o : P) :
    Setoid {x // base x = o} where
  r x y := r.r x.val y.val
  iseqv := ⟨fun _ => r.refl _,fun h => r.symm h,fun a b => r.trans a b⟩

noncomputable def rootOrbitEquiv {F P : Type*} (r : Setoid F) (base : F → P) (o : P)
    (meets : ∀ x, ∃ y, base y = o ∧ r.r x y) :
    Quotient (atRoot r base o) ≃ Quotient r := by
  let f : Quotient (atRoot r base o) → Quotient r :=
    Quotient.lift (fun x => Quotient.mk r x.val) (fun _ _ h => Quotient.sound h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        intro h
        apply Quotient.sound
        change r.r a.val b.val
        exact @Quotient.exact _ r a.val b.val h
  · intro a
    induction a using Quotient.inductionOn with | _ a =>
      obtain ⟨b,hb,hab⟩ := meets a
      exact ⟨Quotient.mk _ ⟨b,hb⟩,Quotient.sound (r.symm hab)⟩

/-- A physical flag is a placed cell and its ordered three edge neighbors
at a site. Squared distance cosine 64 picks exactly the edges of each model. -/
structure Flag (X : Family) where
  kind : Kind
  cell : Cell
  x : Point
  neighbor : Fin 3 → Point
  memberX : cell ∈ X
  separate : Function.Injective neighbor
  cornerFrame : ∃ g : Motion, modelCopy cell kind g ∧
    (∃ y, seed kind y ∧ g.toEquiv y = x) ∧
    ∀ i, ∃ y, seed kind y ∧ g.toEquiv y = neighbor i
  edges : ∀ i, coshSq x (neighbor i) = 64

theorem Flag.isSite {X} (f : Flag X) : site X f.x := by
  obtain ⟨g,h,hx,_⟩ := f.cornerFrame
  exact ⟨f.cell,f.memberX,f.kind,g,h,hx⟩

def Matches {X} (g : Motion) (a b : Flag X) : Prop :=
  a.kind = b.kind ∧ g.toEquiv '' a.cell = b.cell ∧ g.toEquiv a.x = b.x ∧
  ∀ i, g.toEquiv (a.neighbor i) = b.neighbor i

def flagOrbits (X : Family) : Setoid (Flag X) where
  r a b := ∃ g, maps g X X ∧ Matches g a b
  iseqv := by
    constructor
    · intro a
      exact ⟨Motion.id,maps_id X,rfl, by simp [Motion.id],rfl,fun _ => rfl⟩
    · rintro a b ⟨g,gm,k,c,x,n⟩
      refine ⟨g.inv,maps_inv gm,k.symm,?_,?_,?_⟩
      · rw [← c]; simp [Motion.inv]
      · rw [← x]; simp [Motion.inv]
      · intro i; rw [← n i]; simp [Motion.inv]
    · rintro a b c ⟨g,gm,k,h,x,n⟩ ⟨f,fm,l,h',x',n'⟩
      refine ⟨g.then f,maps_then gm fm,k.trans l,?_,?_,?_⟩
      · rw [← h',← h]; simp [Motion.then,Set.image_image]
      · exact (congrArg f.toEquiv x).trans x'
      · intro i; exact (congrArg f.toEquiv (n i)).trans (n' i)

def Flag.transport {X} (f : Flag X) (g : Motion) (m : maps g X X) : Flag X where
  kind := f.kind
  cell := g.toEquiv '' f.cell
  x := g.toEquiv f.x
  neighbor i := g.toEquiv (f.neighbor i)
  memberX := (m _).mp f.memberX
  separate := g.toEquiv.injective.comp f.separate
  edges i := (g.metric _ _).trans (f.edges i)
  cornerFrame := by
    obtain ⟨s,hs,hx,hn⟩ := f.cornerFrame
    refine ⟨s.then g,?_,?_,?_⟩
    · change g.toEquiv '' f.cell = _
      rw [hs]; simp [Motion.then,Set.image_image]
    · obtain ⟨y,hy,he⟩ := hx
      exact ⟨y,hy,congrArg g.toEquiv he⟩
    · intro i; obtain ⟨y,hy,he⟩ := hn i
      exact ⟨y,hy,congrArg g.toEquiv he⟩

/-- Genuine necessity for the geometric family: global flag orbits are
exactly orbits of physical flags at the chosen site. A witnessing motion
between two root flags fixes that site, by the third conjunct of Matches. -/
noncomputable def geometricRootOrbitEquiv (X : Tiling) (o : Point) (ho : site X.val o) :
    Quotient (atRoot (flagOrbits X.val) Flag.x o) ≃ Quotient (flagOrbits X.val) :=
  rootOrbitEquiv _ _ _ (by
    intro a
    obtain ⟨g,gm,go⟩ := X.property.vertexTransitive a.x a.isSite o ho
    exact ⟨a.transport g gm,go,g,gm,rfl,rfl,rfl,fun _ => rfl⟩)

theorem rootWitnessFixes {X o} {a b : {f : Flag X // f.x = o}} {g : Motion}
    (h : Matches g a.val b.val) : g.toEquiv o = o := by
  simpa [a.property,b.property] using h.2.2.1

#print axioms geometricRootOrbitEquiv
end Census.Geometry
