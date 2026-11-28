import FlagRankTables
import KleinFlagSimplex

/-! For developed rank-labelled tetrahedra, an overlap is precisely the
projective face spanned by the common, equal-rank corners. A gallery at
an overlap point supplies the ranks whose barycentric coordinates vanish.
Right multiplication by a projective transition preserves hulls along every
reachable gallery. -/
namespace Census.FlagDevelopment.Models
open Geometry Projective EndpointContinuation KleinFlagSimplex Set
variable {Q G : Type*} [Group G] {A : System Q (Fin 4) G} {M : FlagDevelopment.Models A}

structure RankedSimplices (M : FlagDevelopment.Models A) where
  shape : Q → Data
  valid : ∀ p, (shape p).Valid
  proto : ∀ p, M.proto p = (shape p).body
  facet : ∀ r p, M.facet r p = (shape p).panel r
  cornerMatch : ∀ p r t, t ≠ r →
    M.act (A.shift r p) ((shape (A.next r p)).point (valid _) t) = (shape p).point (valid _) t
  hullShift : ∀ p r S, M.act (A.shift r p) '' hull S = hull (M.act (A.shift r p) '' S)

namespace RankedSimplices
variable (T : RankedSimplices M) {q : Q}

noncomputable def corner (u : A.Lift q) (r : Fin 4) :=
  M.act u.val.2 ((T.shape u.val.1).point (T.valid _) r)

include T in
theorem frameHull (u : A.Lift q) : ∀ S, M.act u.val.2 '' hull S = hull (M.act u.val.2 '' S) := by
  induction A.reached_by_ranks q u with
  | refl => intro S; change M.act 1 '' hull S = hull (M.act 1 '' S); simp
  | @tail i j _ edge ih =>
    obtain ⟨r,rfl⟩ := edge
    intro S
    have compose (X : Set Point) :
        M.act (A.rank q r i).val.2 '' X = M.act i.val.2 '' (M.act (A.shift r i.val.1) '' X) := by
      change M.act (i.val.2*A.shift r i.val.1) '' X = _
      rw [map_mul,image_image]
      rfl
    rw [compose,compose,T.hullShift,ih]

theorem body_as_hull (u : A.Lift q) : M.body u = hull (range (T.corner u)) := by
  change M.act u.val.2 '' M.proto u.val.1 = _
  rw [T.proto,(T.shape _).body_hull (T.valid _),T.frameHull,←Set.range_comp]
  rfl

theorem held_corner (i : A.Lift q) (w : List (Fin 4)) (r : Fin 4) (free : r ∉ w) :
    T.corner (finish i w) r = T.corner i r := by
  induction w generalizing i with
  | nil => rfl
  | cons k w ih =>
    change T.corner (finish (A.rank q k i) w) r = _
    rw [ih _ (fun h => free (List.mem_cons_of_mem _ h))]
    change M.act (i.val.2*A.shift k i.val.1) _ = _
    rw [map_mul]
    exact congrArg (M.act i.val.2) (T.cornerMatch i.val.1 k r (fun eq => free (eq ▸ List.mem_cons_self)))

/-- Each intersection is a common face, including an empty intersection.
The formula selects its vertices explicitly on both ranked tetrahedra. -/
theorem common_face (windows : ∀ u : A.Lift q, M.Window u)
    (strata : M.PreservesStrata q)
    (overlap : ∀ i j : A.Lift q, M.body i ∩ M.body j ⊆ M.contact i j)
    (i j : A.Lift q) :
    M.body i ∩ M.body j = hull (T.corner i '' {r | T.corner i r = T.corner j r}) := by
  let shared : Set (Fin 4) := {r | T.corner i r = T.corner j r}
  ext z
  constructor
  · rintro ⟨hi,hj⟩
    have contact := overlap i j ⟨hi,hj⟩
    obtain ⟨w,_,ends,path⟩ := (windows i).exhaustive M contact
    have crossed := (M.trace_iff strata i w hi).mp path
    obtain ⟨x,hx,rfl⟩ := hi
    have localFace : x ∈ hull ((T.shape i.val.1).point (T.valid _) '' shared) := by
      rw [(T.shape _).face_hull (T.valid _)]
      refine ⟨T.proto _ ▸ hx,?_⟩
      intro r differ
      by_cases used : r ∈ w
      · obtain ⟨y,hy,eq⟩ := crossed r used
        have same := (M.act i.val.2).injective eq
        subst y
        have on : x ∈ (T.shape i.val.1).panel r := T.facet r _ ▸ hy
        exact on.2
      · have fixed := T.held_corner i w r used
        rw [ends] at fixed
        exact False.elim (differ fixed.symm)
    have image := mem_image_of_mem (M.act i.val.2) localFace
    rw [T.frameHull,image_image] at image
    exact image
  · intro h
    rw [T.body_as_hull i,T.body_as_hull j]
    constructor
    · intro l bound
      exact h l (by rintro _ ⟨r,_,rfl⟩; exact bound _ ⟨r,rfl⟩)
    · intro l bound
      exact h l (by rintro _ ⟨r,same,rfl⟩; exact bound _ ⟨r,same.symm⟩)

/-- In source Klein coordinates the same face is cut out by all and only
the required zero-side equations, one for each corner that differs.
Reversing the labels gives its description in the neighboring chart. -/
theorem common_face_equations (windows : ∀ u : A.Lift q, M.Window u)
    (strata : M.PreservesStrata q)
    (overlap : ∀ i j : A.Lift q, M.body i ∩ M.body j ⊆ M.contact i j)
    (i j : A.Lift q) :
    M.body i ∩ M.body j = M.act i.val.2 '' {x | x ∈ (T.shape i.val.1).body ∧
      ∀ r, T.corner i r ≠ T.corner j r → (T.shape i.val.1).side r x = 0} := by
  let shared : Set (Fin 4) := {r | T.corner i r = T.corner j r}
  rw [T.common_face windows strata overlap i j]
  change hull (T.corner i '' shared) = M.act i.val.2 '' {x | x ∈ (T.shape i.val.1).body ∧
    ∀ r ∉ shared, (T.shape i.val.1).side r x = 0}
  rw [←(T.shape _).face_hull (T.valid _) shared,T.frameHull,image_image]
  rfl

#print axioms common_face_equations
#print axioms common_face
end RankedSimplices
end Census.FlagDevelopment.Models
