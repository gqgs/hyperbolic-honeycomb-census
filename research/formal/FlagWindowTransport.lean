import FlagWindows
namespace Census.FlagDevelopment.Models
open Set Geometry EndpointContinuation
variable {Q R G : Type*} [Group G] {A : System Q R G} (M : FlagDevelopment.Models A) {q : Q}

theorem finish_move (h : A.returns q) (u : A.Lift q) (w : List R) :
    finish (A.reindex q h u) w = A.reindex q h (finish u w) := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih =>
    change finish (A.rank q r (A.reindex q h u)) w = A.reindex q h (finish (A.rank q r u) w)
    rw [← A.reindex_rank,ih]

theorem trace_move (h : A.returns q) (u : A.Lift q) (w : List R) :
    M.trace (A.reindex q h u) w = M.act h.val '' M.trace u w := by
  induction w generalizing u with
  | nil => exact M.moveBody h u
  | cons r w ih =>
    change M.side r (A.reindex q h u) ∩ M.trace (A.rank q r (A.reindex q h u)) w =
      M.act h.val '' (M.side r u ∩ M.trace (A.rank q r u) w)
    rw [M.moveSide,← A.reindex_rank,ih,Set.image_inter (M.act _).injective]

def Window.move {u : A.Lift q} (W : M.Window u) (h : A.returns q) : M.Window (A.reindex q h u) where
  words := W.words
  start := W.start
  next := by
    intro w hw r z hz hside
    rw [M.trace_move] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    rw [finish_move,M.moveSide,(M.act h.val).injective.mem_set_image] at hside
    obtain ⟨v,hv,e,hit⟩ := W.next w hw r a ha hside
    refine ⟨v,hv,?_,?_⟩
    · rw [finish_move,e,A.reindex_rank,finish_move]
    · rw [M.trace_move]; exact mem_image_of_mem _ hit

/-- Word checks for one actual frame per reached state suffice, with no
bound on the number of globally reachable frames. -/
noncomputable def extendWindows (K : Set (A.Lift q))
    (reps : ∀ u : A.Lift q, ∃ k ∈ K, k.val.1=u.val.1) (windows : ∀ k ∈ K, M.Window k)
    (u : A.Lift q) : M.Window u := by
  let k := (reps u).choose
  let w := windows k (reps u).choose_spec.1
  let rep := (A.same_state q (reps u).choose_spec.2).exists
  exact rep.choose_spec ▸ w.move M rep.choose

#print axioms extendWindows
end Census.FlagDevelopment.Models
