import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Set

/-! An extensional geometric target. The ordinary Klein coordinates are
sqrt(7) times the stored ones, making all forty model vertices rational. -/
namespace Census.Geometry

structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def V.dot (a b : V) := a.x*b.x + a.y*b.y + a.z*b.z
abbrev Point := {p : V // 7 * p.dot p < 1}
noncomputable def coshSq (a b : Point) : ℝ :=
  (1 - 7 * a.val.dot b.val)^2 /
    ((1 - 7 * a.val.dot a.val) * (1 - 7 * b.val.dot b.val))
def origin : Point := ⟨⟨0,0,0⟩,by norm_num [V.dot]⟩

/-- Preserving the squared distance cosine is equivalent to preserving
distance, since cosh is positive and strictly increasing on nonnegative reals. -/
structure Motion where
  toEquiv : Point ≃ Point
  metric : ∀ x y, coshSq (toEquiv x) (toEquiv y) = coshSq x y

def Motion.id : Motion := ⟨Equiv.refl _,fun _ _ => rfl⟩
def Motion.inv (g : Motion) : Motion :=
  ⟨g.toEquiv.symm, fun x y => by
    simpa using (g.metric (g.toEquiv.symm x) (g.toEquiv.symm y)).symm⟩
def Motion.then (g h : Motion) : Motion :=
  ⟨g.toEquiv.trans h.toEquiv,fun x y => (h.metric _ _).trans (g.metric x y)⟩

inductive Kind | tetra | truncatedTetra | truncatedOcta
deriving DecidableEq

abbrev Z3 := Int × Int × Int
def tetra : List Z3 := [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def twicePlus (a b : Z3) : Z3 := (2*a.1+b.1,2*a.2.1+b.2.1,2*a.2.2+b.2.2)
def integers : List Int := [-2,-1,0,1,2]
def sites : Kind → List Z3
  | .tetra => tetra
  | .truncatedTetra => tetra.flatMap fun a => (tetra.filter (· != a)).map (twicePlus a)
  | .truncatedOcta => integers.flatMap fun x => integers.flatMap fun y =>
      (integers.filter fun z => x*x+y*y+z*z==5).map fun z => (x,y,z)
def denom : Kind → ℝ | .tetra => 5 | .truncatedTetra => 9 | .truncatedOcta => 6
noncomputable def coord (k : Kind) (z : Z3) : V :=
  ⟨z.1 / denom k,z.2.1 / denom k,z.2.2 / denom k⟩
def seed (k : Kind) (x : Point) := ∃ z ∈ sites k, x.val = coord k z

/-- Intersection of all Euclidean closed affine half-spaces containing
the finite model sites. In the Klein chart this is their geodesic hull. -/
def solid (k : Kind) : Set Point :=
  {x | ∀ (n : V) (b : ℝ), (∀ y, seed k y → n.dot y.val ≤ b) → n.dot x.val ≤ b}
abbrev Cell := Set Point
abbrev Family := Set Cell
def modelCopy (c : Cell) (k : Kind) (g : Motion) := c = g.toEquiv '' solid k
def corner (k : Kind) (c : Cell) (x : Point) :=
  ∃ g : Motion, modelCopy c k g ∧ ∃ y, seed k y ∧ g.toEquiv y = x
def site (X : Family) (x : Point) := ∃ c ∈ X, ∃ k, corner k c x
def face (c f : Cell) :=
  f.Nonempty ∧ f ≠ c ∧ ∃ (n : V) (b : ℝ),
    (∀ x ∈ c, n.dot x.val ≤ b) ∧ f = {x | x ∈ c ∧ n.dot x.val = b}
def maps (g : Motion) (X Y : Family) :=
  ∀ c, c ∈ X ↔ g.toEquiv '' c ∈ Y
def inventory : Kind → Nat | .tetra => 8 | .truncatedTetra => 24 | .truncatedOcta => 24

structure Eligible (X : Family) : Prop where
  models : ∀ c ∈ X, ∃ k g, modelCopy c k g
  covers : ∀ x : Point, ∃ c ∈ X, x ∈ c
  faceToFace : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
    a ∩ b = ∅ ∨ (face a (a ∩ b) ∧ face b (a ∩ b))
  locallyFinite : ∀ R : ℝ, {c | c ∈ X ∧ ∃ x ∈ c, coshSq origin x ≤ R}.Finite
  incidence : ∀ x, site X x → ∀ k,
    Nonempty ({c : Cell // c ∈ X ∧ corner k c x} ≃ Fin (inventory k))
  vertexTransitive : ∀ x, site X x → ∀ y, site X y →
    ∃ g : Motion, maps g X X ∧ g.toEquiv x = y

abbrev Tiling := {X : Family // Eligible X}

theorem maps_id (X : Family) : maps Motion.id X X := by
  intro c
  simp [Motion.id]

theorem maps_inv {X Y : Family} {g : Motion} (h : maps g X Y) :
    maps g.inv Y X := by
  intro c
  simpa [Motion.inv] using (h (g.toEquiv.symm '' c)).symm

theorem maps_then {X Y Z : Family} {g h : Motion} (a : maps g X Y)
    (b : maps h Y Z) : maps (g.then h) X Z := by
  intro c
  simpa [Motion.then,Set.image_image,Function.comp_def] using (a c).trans (b _)

/-- Full ambient congruence, with either determinant sign. -/
def ambient : Setoid Tiling where
  r X Y := ∃ g, maps g X.val Y.val
  iseqv := ⟨fun X => ⟨Motion.id,maps_id X.val⟩,
    fun ⟨g,h⟩ => ⟨g.inv,maps_inv h⟩,
    fun ⟨g,a⟩ ⟨h,b⟩ => ⟨g.then h,maps_then a b⟩⟩

abbrev Classes := Quotient ambient
/-- The desired unconditional theorem; a proposition definition does not prove it. -/
def CensusClaim : Prop := Nonempty (Classes ≃ Fin 10242)

def det3 (a b c : V) : ℝ :=
  a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x)
def difference (a b : V) : V := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def orientation (a b c d : Point) := 0 < det3 (difference b.val a.val)
  (difference c.val a.val) (difference d.val a.val)
def preservesOrientation (g : Motion) := ∀ a b c d, orientation a b c d ↔
    orientation (g.toEquiv a) (g.toEquiv b) (g.toEquiv c) (g.toEquiv d)

def oriented : Setoid Tiling where
  r X Y := ∃ g, maps g X.val Y.val ∧ preservesOrientation g
  iseqv := by
    constructor
    · intro X; exact ⟨Motion.id,maps_id _,fun _ _ _ _ => Iff.rfl⟩
    · rintro X Y ⟨g,h,sign⟩
      refine ⟨g.inv,maps_inv h,?_⟩
      intro a b c d
      simpa [Motion.inv] using (sign (g.toEquiv.symm a) (g.toEquiv.symm b)
        (g.toEquiv.symm c) (g.toEquiv.symm d)).symm
    · rintro X Y Z ⟨g,h,s⟩ ⟨g',h',s'⟩
      exact ⟨g.then g',maps_then h h',fun a b c d => (s a b c d).trans (s' _ _ _ _)⟩

def OrientedCensusClaim : Prop := Nonempty (Quotient oriented ≃ Fin 10612)

theorem model_site_counts : (sites .tetra).length = 4 ∧
    (sites .truncatedTetra).length = 12 ∧ (sites .truncatedOcta).length = 24 := by decide

#print axioms maps_then
#print axioms model_site_counts
end Census.Geometry
