import FlagDevelopment
import FlagWindowTransport
namespace Census.PanelDevelopment.Panels
open Set Geometry
variable {I : Type*} {P : Panels I}

/-- Geometric tests on just one placed chamber, with all its strata. -/
def AtLabel (P : Panels I) (i : I) := ∀ x ∈ P.body i, x ∈ interior (P.star i x) ∧
  ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ j ∈ P.labels i x, ∀ k ∈ P.labels i x, ∀ y ∈ U,
    y ∈ P.body j → y ∈ P.body k → y ∈ P.contact j k

theorem Reindex.imageStar (s : P.Reindex) (i : I) (x : Point) :
    s.motion.toEquiv '' P.star i x = P.star (s.indices i) (s.motion.toEquiv x) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨j,h⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨⟨s.indices j.val,(s.contact i j.val x).mp j.property⟩,(s.body j.val t).mp h⟩
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨k,hk⟩ := s.indices.surjective j.val
    obtain ⟨t,ht⟩ := s.motion.toEquiv.surjective z
    have wall := j.property
    change s.motion.toEquiv x ∈ P.contact (s.indices i) j.val at wall
    rw [← hk] at wall hj
    rw [← ht] at hj
    exact ⟨t,mem_iUnion.mpr ⟨⟨k,(s.contact i k x).mpr wall⟩,(s.body k t).mpr hj⟩,ht⟩

theorem Reindex.atLabel (s : P.Reindex) {i : I} (cert : P.AtLabel i) : P.AtLabel (s.indices i) := by
  let h : Point ≃ₜ Point := ⟨s.motion.toEquiv,s.motion.continuous,s.motion.inv.continuous⟩
  intro z hz
  obtain ⟨x,rfl⟩ := s.motion.toEquiv.surjective z
  obtain ⟨inside,U,op,hx,agree⟩ := cert x ((s.body _ _).mpr hz)
  refine ⟨?_,h '' U,h.isOpenMap _ op,mem_image_of_mem _ hx,?_⟩
  · rw [← s.imageStar]
    change h x ∈ interior (h '' P.star i x)
    rw [← h.image_interior]; exact mem_image_of_mem _ inside
  · intro j hj k hk y hy hjy hky
    obtain ⟨j,rfl⟩ := s.indices.surjective j
    obtain ⟨k,rfl⟩ := s.indices.surjective k
    obtain ⟨a,ha,rfl⟩ := hy
    exact (s.contact _ _ _).mp (agree j ((s.contact _ _ _).mpr hj) k ((s.contact _ _ _).mpr hk) a ha
      ((s.body _ _).mpr hjy) ((s.body _ _).mpr hky))

/-- The chart hypotheses on orbit representatives imply them everywhere. -/
theorem localStarsOfReps (K : Set I) (reps : ∀ i, ∃ k ∈ K, ∃ s : P.Reindex, s.indices k=i)
    (cert : ∀ k ∈ K, P.AtLabel k) : P.LocalStars := by
  have each (i : I) : P.AtLabel i := by
    obtain ⟨k,hk,s,rfl⟩ := reps i
    exact s.atLabel (cert k hk)
  exact ⟨fun i x hx => (each i x hx).1,fun i x hx => (each i x hx).2⟩

end Census.PanelDevelopment.Panels

namespace Census.FlagDevelopment.Models
open Set Geometry EndpointContinuation
variable {Q R G : Type*} [Group G] {A : System Q R G} (M : FlagDevelopment.Models A) {q : Q}

/-- Check each of the two local obligations on one frame per reached state.
The source quotient and the map are the actual gallery constructions. -/
theorem representativeDevelopment [Finite Q] (K : Set (A.Lift q))
    (reps : ∀ u : A.Lift q, ∃ k ∈ K, k.val.1=u.val.1)
    (windows : ∀ k ∈ K, M.Window k)
    (geometry : ∀ k ∈ K, (M.panels (M.extendWindows K reps windows)).AtLabel k)
    (x : M.body (A.base q)) :
    let P := M.panels (M.extendWindows K reps windows)
    ∃ e : P.Space ≃ₜ Point, (∀ y, e y = P.develop y) ∧ LocallyFinite P.body ∧
      (∀ y, ∃ i, y ∈ P.body i) := by
  let W := M.extendWindows K reps windows
  let P := M.panels W
  have orbit (i : A.Lift q) : ∃ k ∈ K, ∃ s : P.Reindex, s.indices k=i := by
    obtain ⟨k,hk,eq⟩ := reps i
    obtain ⟨h,he,_⟩ := A.same_state q eq
    exact ⟨k,hk,M.reindex W h,he⟩
  have stars := PanelDevelopment.Panels.localStarsOfReps K orbit geometry
  exact ⟨M.development W stars x,M.development_apply W stars x,M.locallyFinite W stars x,M.cover W stars x⟩

#print axioms representativeDevelopment
end Census.FlagDevelopment.Models
