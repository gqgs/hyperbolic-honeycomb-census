import OneCapCoarseSupport
import OneCapComponentPacket
import OneCapPhysicalMoves

/-! Assembly of a rank-three component into its prescribed model solid.
The proof uses the actual projective frames and the finite octant cover
at its cell center. It produces an internal gallery to a tetrahedron
containing each point of that solid. -/
namespace Census.OneCap.Coarse
open Geometry Set FlagVertexStars FlagStarArithmetic FlagDevelopment.Models EndpointContinuation
open OneCap.Physical OneCap.ResidueGeo

private theorem frame_image (g h : Frame) (S : Set Point) :
    (g*h).val '' S = g.val '' (h.val '' S) := by rw [image_image]; rfl

def held (g : Frame) (p : Fin 56) : Cell := g.val '' markedCell p

def owner {e : Fin 2} {q : Fin 56} (u : (system e).Lift q) : Cell := held u.val.2 u.val.1

theorem inside {e : Fin 2} {q : Fin 56} (u : (system e).Lift q) :
    (models e).body u ⊆ owner u := image_mono (prototype_inside _)

theorem internal {e : Fin 2} {q : Fin 56} (u : (system e).Lift q) (r : Fin 4) (hr : r ≠ 3) :
    owner ((system e).rank q r u) = owner u := by
  change (u.val.2 * (system e).shift r u.val.1).val '' markedCell (next e u.val.1 r) = _
  rw [frame_image]
  exact congrArg (fun X : Set Point => u.val.2.val '' X) (move_owner e _ _ hr)

theorem owner_finish {e : Fin 2} {q : Fin 56} (u : (system e).Lift q) (w : List (Fin 4))
    (hw : ∀ r ∈ w, r ≠ 3) : owner (finish u w) = owner u := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih =>
    exact (ih _ (fun t ht => hw t (List.mem_cons_of_mem _ ht))).trans (internal u r (hw r List.mem_cons_self))

variable {e : Fin 2} {J : Type*} (T : Packet e 3 J)

private theorem held_walk (i : J) (w : List (Fin 4)) (hw : ∀ r ∈ w, r ≠ 3) :
    held (T.component.frame (FlagVertexStars.walk T.next i w)) (T.component.state (FlagVertexStars.walk T.next i w)) =
      held (T.component.frame i) (T.component.state i) := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih =>
    apply (ih (T.next i r) (fun t ht => hw t (List.mem_cons_of_mem _ ht))).trans
    have hr := hw r List.mem_cons_self
    change held (T.component.frame (T.component.next i r)) (T.component.state (T.component.next i r)) = _
    rw [T.component.states i r hr,T.component.frames i r hr,held,frame_image]
    exact congrArg (fun X : Set Point => (T.component.frame i).val '' X) (move_owner e _ _ hr)

private theorem held_eq (i j : J) :
    held (T.component.frame i) (T.component.state i) = held (T.component.frame j) (T.component.state j) := by
  have h := held_walk T j (T.component.path j i) (T.component.allowed j i)
  have he : FlagVertexStars.walk T.next j (T.component.path j i) = i := T.component.ends j i
  rwa [he] at h

/-- The entire finite center star is precisely this *actual model convex hull*. -/
theorem owner_union [Finite J] (i : J) : held (T.component.frame i) (T.component.state i) =
    ⋃ j : J, (T.flag j).body := by
  ext x
  constructor
  · intro hx
    letI : Nonempty J := ⟨i⟩
    obtain ⟨j,ht⟩ := T.component.cover.covers T.component.apex T.component.apexZero x
    apply mem_iUnion.mpr
    refine ⟨j,bodyOfTangent _ _ ht ?_⟩
    rw [held_eq T i j] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    let P := ResidueData.placement (ResidueData.frame (T.embed j))
    let v := ResidueData.validPlacement (ResidueData.frame (T.embed j))
    apply (push_side_nonneg (simplex _) v 3 _).mpr
    change 0 ≤ (simplex _).side 3 ((P.motion v).toEquiv.symm ((P.motion v).toEquiv y))
    simpa only [Equiv.symm_apply_apply] using clip_owner _ hy
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [held_eq T i j]
    change x ∈ (T.component.simplex j).body at hj
    rw [← T.component.body j] at hj
    exact image_mono (prototype_inside _) hj

/-- At *any reached translate*, every point of its coarse cell belongs to
the body of a reached flag in that same rank-three component. -/
theorem reached_owner [Finite J] {q : Fin 56} (u : (system e).Lift q) (i : J)
    (hs : u.val.1 = T.component.state i) {x : Point} (hx : x ∈ owner u) :
    ∃ w : List (Fin 4), (∀ r ∈ w, r ≠ 3) ∧ x ∈ (models e).body (finish u w) := by
  obtain ⟨y,hy,rfl⟩ := hx
  let C := T.component
  let g := u.val.2 * (C.frame i)⁻¹
  have rebased : u.val.2 = g * C.frame i := by simp [g,mul_assoc]
  have here : (C.frame i).val y ∈ held (C.frame i) (C.state i) := ⟨y,hs ▸ hy,rfl⟩
  rw [owner_union T i] at here
  obtain ⟨j,hj⟩ := mem_iUnion.mp here
  have loc := C.follow g (C.path i j) (C.allowed i j) i u hs rebased
  rw [C.ends] at loc
  refine ⟨C.path i j,C.allowed i j,?_⟩
  change u.val.2.val y ∈ (finish u (C.path i j)).val.2.val '' (simplex (finish u (C.path i j)).val.1).body
  rw [loc.1,loc.2,frame_image,rebased]
  refine ⟨(C.frame i).val y,?_,rfl⟩
  exact (C.body j).symm ▸ hj

#print axioms owner_union
#print axioms reached_owner
end Census.OneCap.Coarse
