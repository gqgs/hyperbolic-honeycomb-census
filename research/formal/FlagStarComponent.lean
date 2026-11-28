import FlagVertexStars

/-! Transfer one canonical physical component to any actual flag based at a
state in it. The rows may repeat the abstract state, but the full ordered
frames have to agree under every rank step and path. -/
namespace Census.FlagVertexStars
open Geometry Projective KleinFlagSimplex FlagStarArithmetic VertexConeCover
open FlagDevelopment FlagDevelopment.Models EndpointContinuation Set

def walk {J : Type*} (next : J → Fin 4 → J) (i : J) : List (Fin 4) → J
  | [] => i
  | r :: w => walk next (next i r) w

variable {Q G : Type*} [Group G] {A : System Q (Fin 4) G} {M : Models A}

structure Component (M : Models A) (a : Fin 4) (J : Type*) where
  state : J → Q
  frame : J → G
  next : J → Fin 4 → J
  states : ∀ j r, r ≠ a → state (next j r) = A.next r (state j)
  frames : ∀ j r, r ≠ a → frame (next j r) = frame j * A.shift r (state j)
  simplex : J → Data
  body : ∀ j, M.act (frame j) '' M.proto (state j) = (simplex j).body
  side : ∀ j r, M.act (frame j) '' M.facet r (state j) = (simplex j).panel r
  apex : Point
  apexZero : ∀ j (r : Other a), (simplex j).side r.val apex = 0
  cover : CoverTest simplex a
  clip : ∀ i j, ClipTest (simplex i) (simplex j) a
  path : J → J → List (Fin 4)
  allowed : ∀ i j, ∀ r ∈ path i j, r ≠ a
  ends : ∀ i j, walk next i (path i j) = j
  forced : ∀ i j, ∀ r ∈ path i j, PanelTest (simplex i) (simplex j) a r

namespace Component
variable {a : Fin 4} {J : Type*} (C : Component M a J) {q : Q}

theorem follow (g : G) (w : List (Fin 4)) (ok : ∀ r ∈ w, r ≠ a) (i : J) (u : A.Lift q)
    (hs : u.val.1 = C.state i) (hf : u.val.2 = g * C.frame i) :
    (finish u w).val.1 = C.state (walk C.next i w) ∧
    (finish u w).val.2 = g * C.frame (walk C.next i w) := by
  induction w generalizing i u with
  | nil => exact ⟨hs,hf⟩
  | cons r w ih =>
    have hr := ok r List.mem_cons_self
    apply ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)) (C.next i r) (A.rank q r u)
    · change A.next r u.val.1 = _
      rw [hs,C.states i r hr]
    · change u.val.2 * A.shift r u.val.1 = _
      rw [hs,hf,C.frames i r hr,mul_assoc]

noncomputable def patch (u : A.Lift q) (i : J) (hs : u.val.1 = C.state i) : Patch M u a J := by
  let g := u.val.2 * (C.frame i)⁻¹
  let lab (j : J) := finish u (C.path i j)
  have f0 : u.val.2 = g * C.frame i := by simp [g,mul_assoc]
  have loc (j : J) : (lab j).val.1 = C.state j ∧ (lab j).val.2 = g * C.frame j := by
    simpa [lab,C.ends] using C.follow g _ (C.allowed i j) i u hs f0
  refine ⟨lab,i,Subtype.ext (Prod.ext ((loc i).1.trans hs.symm) ((loc i).2.trans f0.symm)),
    C.simplex,M.motion g,?_,?_,?_,C.apex,C.apexZero,C.cover,C.clip i,C.path,?_,C.forced⟩
  · intro j
    change M.act (lab j).val.2 '' M.proto (lab j).val.1 = M.act g '' (C.simplex j).body
    rw [(loc j).1,(loc j).2,← C.body,map_mul,Set.image_image]
    rfl
  · intro j r
    change M.act (lab j).val.2 '' M.facet r (lab j).val.1 = M.act g '' (C.simplex j).panel r
    rw [(loc j).1,(loc j).2,← C.side,map_mul,Set.image_image]
    rfl
  · intro j r hr
    refine ⟨C.next j r,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change A.next r (lab j).val.1 = _
      rw [(loc j).1,(loc (C.next j r)).1,C.states j r hr]
    · change (lab j).val.2 * A.shift r (lab j).val.1 = _
      rw [(loc j).1,(loc j).2,(loc (C.next j r)).2,C.frames j r hr,mul_assoc]
  · intro j k
    obtain ⟨st,fr⟩ := C.follow g _ (C.allowed j k) j (lab j) (loc j).1 (loc j).2
    rw [C.ends] at st fr
    exact Subtype.ext (Prod.ext (st.trans (loc k).1.symm) (fr.trans (loc k).2.symm))

end Component

/-- One entry for every abstract state and omitted rank suffices for all
reachable placed labels. The same component may serve many states. -/
theorem fromComponents [Finite Q] {q : Q} (windows : ∀ u : A.Lift q, M.Window u)
    (strata : M.PreservesStrata q) (empty : ∀ p, ∀ z ∈ M.proto p, ∃ a, z ∉ M.facet a p)
    {J : Q → Fin 4 → Type*} [∀ p a, Finite (J p a)]
    (tables : ∀ p a, Component M a (J p a)) (root : ∀ p a, J p a)
    (state : ∀ p a, (tables p a).state (root p a) = p) (seed : M.body (A.base q)) :
    ∃ h : (M.panels windows).Space ≃ₜ Point,
      (∀ z, h z = (M.panels windows).develop z) ∧ LocallyFinite (M.panels windows).body ∧
      ∀ z, ∃ i : A.Lift q, z ∈ M.body i := by
  have chart (u : A.Lift q) : (M.panels windows).AtLabel u := by
    apply atLabel windows strata (M.noCommonSide empty u) (J:=J u.val.1)
    exact fun a => (tables u.val.1 a).patch u (root u.val.1 a) (state _ _).symm
  have localStars : (M.panels windows).LocalStars :=
    ⟨fun i x hx => (chart i x hx).1,fun i x hx => (chart i x hx).2⟩
  exact ⟨M.development windows localStars seed,M.development_apply windows localStars seed,
    M.locallyFinite windows localStars seed,M.cover windows localStars seed⟩

#print axioms fromComponents
#print axioms Component.patch
end Census.FlagVertexStars
