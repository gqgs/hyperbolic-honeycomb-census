import OneCapPhysicalMoveChecks
import OneCapPhysicalFaces

namespace Census.OneCap.Physical
open Geometry Projective SiteSolids PrimalOrbit Set
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem represents_model (q : Fin 56) (z : Z3) (hz : z ∈ sites (kind q)) :
    Represents (modelPoint q z hz) (image q z) :=
  ⟨rawTime_pos (physical.motions _) _ z hz,placedHom (physical.motions _) _ z hz⟩

theorem move_site (e : Fin 2) (q : Fin 56) (r j : Fin 4) (hj : j ≠ r) {p : Point}
    (hp : p ∈ subSites (next e q r) j) :
    (mapFrame (index e q r)).val p ∈ subSites q j := by
  obtain ⟨z,hz,hs,rfl⟩ := hp
  obtain ⟨_,hlev⟩ := (selected_iff _ _ _).mp hs
  have chk := List.all_eq_true.mp (move_checked e q r) z hz
  let w := targetSeed e q r z
  have on : ∃ k : Fin 4, k ≠ r ∧ level (next e q r) k z = 0 := ⟨j,hj,hlev⟩
  simp only [on,if_true,decide_eq_true_eq] at chk
  obtain ⟨hw,hpos,hmatch⟩ := chk
  have hA := represents_act (validPlacement (index e q r)).forwardSim
    (represents_model _ z hz) hpos
  exact ⟨w,hw,(selected_iff q j w).mpr ⟨hw,hmatch j hj hlev⟩,
    represents_unique (represents_model q w hw) hA⟩

theorem move_sets (e : Fin 2) (q : Fin 56) (r j : Fin 4) (hj : j ≠ r) :
    (mapFrame (index e q r)).val '' subSites (next e q r) j = subSites q j := by
  ext p; constructor
  · rintro ⟨y,hy,rfl⟩; exact move_site e q r j hj hy
  · intro hp
    let n := next e q r
    have hn : next e n r = q := (system e).reverseState r q
    have hsrc : p ∈ subSites (next e n r) j := hn.symm ▸ hp
    have inN := move_site e n r j hj hsrc
    refine ⟨_,inN,?_⟩
    have eG : (system e).shift r q * (system e).shift r n = 1 := (system e).reverseFrame r q
    exact congrArg (fun g : Frame => g.val p) eG

theorem move_rankedFace (e : Fin 2) (q : Fin 56) (r j : Fin 4) (hj : j ≠ r) :
    (mapFrame (index e q r)).val '' rankedFace (next e q r) j = rankedFace q j := by
  change (((placement _).motion (validPlacement (index e q r))).toEquiv) '' hull _ = hull _
  rw [Projective.image_hull]
  exact congrArg hull (move_sets e q r j hj)

/-- Crossing any of the three internal flag panels retains the identical
placed model cell, including rank zero's nontrivial endpoint motion. -/
theorem move_owner (e : Fin 2) (q : Fin 56) (r : Fin 4) (hr : r ≠ 3) :
    (mapFrame (index e q r)).val '' markedCell (next e q r) = markedCell q := by
  simpa only [full_face] using move_rankedFace e q r 3 hr.symm

#print axioms move_rankedFace
#print axioms move_owner
end Census.OneCap.Physical
