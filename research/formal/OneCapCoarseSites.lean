import OneCapCoarseFamily
import OneCapPhysicalMetric

/-! Vertex transitivity for the two one-cap extensions. Every marked
solid vertex lying in a flag is its rank-zero site. Paths in the site
link give a representative of every flag state fixing the origin. -/
namespace Census.OneCap.Coarse
open Geometry Projective Set OneCap.Physical SiteSolids EndpointContinuation FlagDevelopment.Models

private def siteTest (p : Fin 56) := (sites (kind p)).all fun z =>
  let v := image p z
  decide ((∀ i : Fin 4, 0 ≤ imv (adjoint p) v i) →
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem siteTest_pass (p : Fin 56) : siteTest p = true := by
  fin_cases p <;> decide +kernel

theorem only_site (p : Fin 56) {x : Point} (body : x ∈ (simplex p).body)
    (seed : x ∈ placedSeeds physical (Physical.owner p)) : x = origin := by
  obtain ⟨y,⟨z,hz,eq⟩,rfl⟩ := seed
  have same : y=placedSite _ z hz := Subtype.ext eq
  subst y
  have rep := placedHom (physical.motions (Physical.owner p)) _ z hz
  have pos : 0 < (image p z 3:ℝ) := by exact_mod_cast rawTime_pos (physical.motions _) _ z hz
  have ok (r : Fin 4) : 0 ≤ imv (adjoint p) (image p z) r := by
    have sign : 0 ≤ (imv (adjoint p) (image p z) r : ℝ) / image p z 3 :=
      (body r).trans_eq ((simplex p).side_represents r _ (image p z) rep)
    have hh := (le_div_iff₀ pos).mp sign
    simpa only [zero_mul,Int.cast_nonneg] using hh
  have proof := of_decide_eq_true (List.all_eq_true.mp (siteTest_pass p) z hz) ok
  have x0 := rep 0
  have x1 := rep 1
  have x2 := rep 2
  change _ = (image p z 0:ℝ)/(image p z 3:ℝ) at x0
  change _ = (image p z 1:ℝ)/(image p z 3:ℝ) at x1
  change _ = (image p z 2:ℝ)/(image p z 3:ℝ) at x2
  apply flat_inj
  exact Prod.ext (by simpa only [proof.1,Int.cast_zero,zero_div] using x0)
    (Prod.ext (by simpa only [proof.2.1,Int.cast_zero,zero_div] using x1)
      (by simpa only [proof.2.2,Int.cast_zero,zero_div] using x2))

theorem site_lift {e : Fin 2} {q : Fin 56} (assembly : Assembles e q) {x : Point}
    (hx : site (family e q) x) : ∃ u : (system e).Lift q, u.val.2.val origin = x := by
  obtain ⟨A,⟨u,rfl⟩,k,hc⟩ := hx
  obtain ⟨g,copy,y,hy,rfl⟩ := hc
  have inA : g.toEquiv y ∈ owner u := copy ▸ ⟨_,fun n b test => test _ hy,rfl⟩
  obtain ⟨w,hw,body⟩ := assembly _ _ inA
  let v := finish u w
  have hco : corner k (owner v) (g.toEquiv y) := (owner_finish u w hw).symm ▸ ⟨g,copy,y,hy,rfl⟩
  obtain ⟨_,z,seed,he⟩ := (intrinsicCorners (owner_copy v) k (g.toEquiv y)).mp hco
  obtain ⟨b,hb,eb⟩ := body
  have same : b = (motion physical (Physical.owner v.val.1)).toEquiv z :=
    v.val.2.val.injective (eb.trans he.symm)
  have at0 := only_site v.val.1 hb (same.symm ▸ ⟨z,seed,rfl⟩)
  exact ⟨v,at0 ▸ eb⟩

/-- A shortest positive-rank gallery from state zero to each state of
the quotient link. Both endpoints replay the same 56 words. -/
private def siteWords : Array (List (Fin 4)) := #[
  [],
  [2],
  [2,3],
  [2,3,2],
  [2,3,2,3],
  [2,3,2,3,2],
  [2,3,2,3,2,3],
  [1],
  [1,2],
  [1,2,3],
  [1,2,3,2],
  [1,2,3,2,3],
  [2,1],
  [2,1,3],
  [1,2,1],
  [1,2,1,3],
  [2,1,3,2],
  [2,1,3,2,3],
  [2,3,2,1],
  [2,3,2,1,3],
  [2,1,3,2,1],
  [2,1,3,2,1,3],
  [2,3,2,1,3,2],
  [2,3,2,1,3,2,3],
  [2,1,3,2,1,3,2],
  [2,1,3,2,1,3,2,3],
  [2,3,2,1,3,2,3,2],
  [2,1,3,2,1,3,2,3,2],
  [2,3,2,3,2,1],
  [2,3,2,3,2,1,3],
  [2,3,2,1,3,2,1],
  [2,3,2,1,3,2,1,3],
  [2,3,2,3,2,1,3,2],
  [2,3,2,3,2,1,3,2,3],
  [2,3,2,3,2,1,3,2,3,2],
  [2,3,2,1,3,2,1,3,2,3,2],
  [2,3,2,1,3,2,1,3,2],
  [2,3,2,1,3,2,1,3,2,3],
  [2,3,2,3,2,1,3,2,3,2,1],
  [2,3,2,1,3,2,1,3,2,3,2,1],
  [2,3,2,1,3,2,1,3,2,1,3,2,1],
  [2,3,2,1,3,2,1,3,2,1,3,2,1,3],
  [2,3,2,1,3,2,1,3,2,1,3,2,1,3,2],
  [2,3,2,1,3,2,3,2,1],
  [2,1,3,2,1,3,2,3,2,1],
  [2,3,2,1,3,2,1,3,2,1],
  [2,3,2,1,3,2,1,3,2,1,3],
  [2,3,2,1,3,2,1,3,2,1,3,2],
  [2,3,2,1,3,2,1,3,2,1,3,2,3],
  [2,3,2,1,3,2,1,3,2,1,3,2,3,2],
  [2,3,2,1,3,2,1,3,2,1,3,2,3,2,3],
  [2,3,2,1,3,2,1,3,2,1,3,2,1,3,2,1],
  [2,3,2,1,3,2,1,3,2,1,3,2,3,2,1],
  [2,3,2,1,3,2,1,3,2,1,3,2,3,2,1,3],
  [2,3,2,1,3,2,1,3,2,1,3,2,3,2,1,3,2],
  [2,3,2,1,3,2,1,3,2,1,3,2,3,2,1,3,2,3]]

private def fromZero (p : Fin 56) := siteWords[p.val]!

private theorem words_good (e : Fin 2) (p : Fin 56) :
    0 ∉ fromZero p ∧ (fromZero p).foldl (next e) 0 = p := by
  fin_cases e <;> decide +revert +kernel

private theorem finish_state {e : Fin 2} {q : Fin 56} (u : (system e).Lift q) (w : List (Fin 4)) :
    (finish u w).val.1 = w.foldl (next e) u.val.1 := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih => exact ih _

private def identitySteps (e : Fin 2) : Fin 56 → List (Fin 4) → Bool
  | _, [] => true
  | p, r::w => index e p r == 13 && identitySteps e (next e p r) w

private theorem identity_words (e : Fin 2) : ∀ p : Fin 56, identitySteps e 0 (fromZero p) = true := by
  fin_cases e <;> decide +kernel

private theorem identity_move : mapFrame 13 = 1 := by
  apply Subtype.ext
  apply ResidueFan.lifts_unique (ResidueFan.lifts_act (sim 13) (fun _ => rfl))
  exact ResidueFan.lifts_id (by decide : (0:Int)<1) (by decide +kernel)

private theorem finish_frame {e : Fin 2} {q : Fin 56} (u : (system e).Lift q) (w : List (Fin 4))
    (ok : identitySteps e u.val.1 w = true) : (finish u w).val.2 = u.val.2 := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih =>
    obtain ⟨id,rest⟩ := Bool.and_eq_true_iff.mp ok
    have ix : index e u.val.1 r = 13 := beq_iff_eq.mp id
    apply (ih ((system e).rank q r u) rest).trans
    change u.val.2 * mapFrame (index e u.val.1 r) = _
    rw [ix,identity_move,mul_one]

/-- Each canonical state's exact, unrotated frame occurs at the base site. -/
theorem root_gauge (e : Fin 2) (p : Fin 56) :
    ∃ u : (system e).Lift 0, u.val.1 = p ∧ u.val.2 = 1 := by
  let b := (system e).base 0
  exact ⟨finish b (fromZero p),(finish_state b _).trans (words_good e p).2,
    finish_frame b _ (identity_words e p)⟩

private theorem moves_owner {e : Fin 2} {q : Fin 56} (g : (system e).returns q) (u : (system e).Lift q) :
    owner ((system e).reindex q g u) = g.val.val '' owner u := by
  change (g.val*u.val.2).val '' markedCell _ = g.val.val '' (u.val.2.val '' markedCell _)
  rw [image_image]
  rfl

theorem return_maps {e : Fin 2} {q : Fin 56} (g : (system e).returns q) :
    maps ((models e).motion g.val) (family e q) (family e q) := by
  intro A
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,moves_owner g u⟩
  · rintro ⟨u,hu⟩
    refine ⟨((system e).reindex q g).symm u,?_⟩
    apply g.val.val.injective.image_injective
    rw [← moves_owner,Equiv.apply_symm_apply]
    exact hu

theorem site_orbit (e : Fin 2) (assembly : Assembles e 0) {x : Point} (hx : site (family e 0) x) :
    ∃ g : (system e).returns 0, g.val.val origin = x := by
  obtain ⟨u,hu⟩ := site_lift assembly hx
  obtain ⟨v,same,fr⟩ := root_gauge e u.val.1
  have fixes : v.val.2.val origin = origin := fr ▸ rfl
  obtain ⟨g,hg⟩ := ((system e).same_state_iff 0 v u).mp same
  refine ⟨g,?_⟩
  calc g.val.val origin = g.val.val (v.val.2.val origin) := (congrArg g.val.val fixes).symm
       _ = u.val.2.val origin := congrArg (fun z : (system e).Lift 0 => z.val.2.val origin) hg
       _ = x := hu

theorem vertex_transitive (e : Fin 2) (assembly : Assembles e 0) {x y : Point}
    (hx : site (family e 0) x) (hy : site (family e 0) y) :
    ∃ g : Motion, maps g (family e 0) (family e 0) ∧ g.toEquiv x = y := by
  obtain ⟨a,rfl⟩ := site_orbit e assembly hx
  obtain ⟨b,rfl⟩ := site_orbit e assembly hy
  let g := b*a⁻¹
  refine ⟨(models e).motion g.val,return_maps g,?_⟩
  change b.val.val (a.val.val.symm (a.val.val origin)) = _
  rw [Equiv.symm_apply_apply]

#print axioms only_site
#print axioms vertex_transitive
end Census.OneCap.Coarse
