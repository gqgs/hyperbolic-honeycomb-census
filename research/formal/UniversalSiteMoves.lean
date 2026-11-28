import UniversalSiteTransitivity
import OneCapPhysicalMoves

/-! Physical face chains of all seven normalized flag types agree across
each allowed relative isometry. Integer homogeneous tests recover the
destination model seed in the source model's own frame. -/
namespace Census.UniversalSite
open Geometry SiteSolids PrimalOrbit Projective Set RegisterGauge EndpointRegister
open OneCap.Physical (markedCell modelPoint subSites rankedFace)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev src (k : Fin 32) := representative (source k)
private abbrev dst (k : Fin 32) := representative (target k)
private def mapped (k : Fin 32) (z : Z3) := imv (matrixAt k) (OneCap.Physical.image (dst k) z)
private def label (k : Fin 32) (z : Z3) : Z3 :=
  let b := imv (OneCap.Physical.place (src k)).backward (mapped k z)
  let D := zDen (OneCap.Physical.kind (src k))
  (b 0*D/b 3,b 1*D/b 3,b 2*D/b 3)

private def test (k : Fin 32) :=
  (sites (OneCap.Physical.kind (dst k))).all fun z =>
    let w := label k z
    if ∃ r : Fin 4, r ≠ direction k ∧ OneCap.Physical.level (dst k) r z=0 then
      decide (w∈sites (OneCap.Physical.kind (src k)) ∧ samePlace (mapped k z) (OneCap.Physical.image (src k) w) ∧
        ∀ r : Fin 4, r≠direction k → OneCap.Physical.level (dst k) r z=0 → OneCap.Physical.level (src k) r w=0)
    else true

private theorem all_frames (k : Fin 32) : test k=true := by fin_cases k <;> decide +kernel

private theorem represents (q : Fin 56) (z : Z3) (hz : z ∈ sites (OneCap.Physical.kind q)) :
    Represents (modelPoint q z hz) (OneCap.Physical.image q z) :=
  ⟨rawTime_pos (OneCap.Physical.physical.motions _) _ z hz,
    placedHom (OneCap.Physical.physical.motions _) _ z hz⟩

private theorem seed_step (k : Fin 32) (r : Fin 4) (ne : r≠direction k) {x : Point} (mem : x∈subSites (dst k) r) :
    (isometry k).val x ∈ subSites (src k) r := by
  obtain ⟨z,hz,hs,rfl⟩ := mem
  obtain ⟨_,lev⟩ := (OneCap.Physical.selected_iff _ _ _).mp hs
  have test := List.all_eq_true.mp (all_frames k) z hz
  have on : ∃ j : Fin 4, j≠direction k ∧ OneCap.Physical.level (dst k) j z=0 := ⟨r,ne,lev⟩
  simp only [on,if_true,decide_eq_true_eq] at test
  obtain ⟨hw,positive,retain⟩ := test
  exact ⟨_,hw,(OneCap.Physical.selected_iff _ _ _).mpr ⟨hw,retain r ne lev⟩,
    represents_unique (represents _ _ hw) (represents_act (sim k) (represents _ _ hz) positive)⟩

variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)

private theorem site_allowed (i : Fin p.n) (r j : Fin 4) (ne : j≠r) {x : Point}
    (hit : x∈subSites (representative (stateType (a.rank r i))) j) :
    ((system hp a).shift r i).val x ∈ subSites (representative (stateType i)) j := by
  obtain ⟨s,d,t⟩ := allowed hp a r i
  change source (key a r i)=_ at s
  change direction (key a r i)=_ at d
  change target (key a r i)=_ at t
  apply (show subSites (src (key a r i)) j = subSites (representative (stateType i)) j by rw [src,s]) ▸
    seed_step (key a r i) j (fun eq => ne (eq.trans d))
  simpa only [dst,t] using hit

theorem face_match (i : Fin p.n) (r j : Fin 4) (ne : j≠r) :
    ((system hp a).shift r i).val '' rankedFace (representative (stateType (a.rank r i))) j =
      rankedFace (representative (stateType i)) j := by
  change (((RegisterGauge.placement (key a r i)).motion (placement_valid _)).toEquiv) '' hull _ = hull _
  rw [image_hull]
  apply congrArg hull
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact site_allowed hp a i r j ne hy
  · intro hx
    let n := a.rank r i
    have ret : a.rank r n=i := a.rank_back r i
    have input : x∈subSites (representative (stateType (a.rank r n))) j := ret.symm ▸ hx
    have lifted := site_allowed hp a n r j ne input
    refine ⟨_,lifted,?_⟩
    exact congrArg (fun g : OneCap.Frame => g.val x) ((system hp a).reverseFrame r i)

theorem matches_owner (i : Fin p.n) (r : Fin 4) (nr : r≠3) :
    ((system hp a).shift r i).val '' markedCell (representative (stateType (a.rank r i))) =
      markedCell (representative (stateType i)) := by
  simpa only [OneCap.Physical.full_face] using face_match hp a i r 3 nr.symm

#print axioms face_match
#print axioms matches_owner
end Census.UniversalSite
