import OneCapPhysicalRows
import OneCapFlags
import SolidDiameters
import FaceReality

namespace Census.OneCap.Physical
open Geometry Projective SiteSolids SiteFan Set
set_option maxRecDepth 130000
set_option maxHeartbeats 10000000

def physical : setup0.Valid := certify setup0 forward0 backward0 products0 seeds0
def rootCell (f : Fin 56) := cell (motion physical) setup0.kind f
def markedCell (q : Fin 56) := rootCell (owner q)
noncomputable def modelPoint (q : Fin 56) (z : Z3) (hz : z ∈ sites (kind q)) :=
  (motion physical (owner q)).toEquiv (placedSite _ z hz)
def subSites (q : Fin 56) (r : Fin 4) : Set Point :=
  {y | ∃ z, ∃ hz : z ∈ sites (kind q), z ∈ chain q r ∧ modelPoint q z hz = y}

theorem checkedRows (q : Fin 56) (r : Fin 4) :
    centerCheck q r = true ∧ ∀ z ∈ sites (kind q), level q r z ≤ 0 := by
  have hits := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (rows_checked q)).1 r (List.mem_finRange r)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hits
  exact ⟨a,fun z hz => of_decide_eq_true (List.all_eq_true.mp b z hz)⟩

theorem chain_shape (q : Fin 56) : (chain q 0).length = 1 ∧ (chain q 1).length = 2 ∧
    ((chain q 2).length = 3 ∨ (chain q 2).length = 4 ∨ (chain q 2).length = 6) ∧
    chain q 3 = sites (kind q) ∧
    ∀ j : Fin 3, (chain q j.castSucc).all (fun z => (chain q j.succ).contains z) = true :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (rows_checked q)).2

/-- All source model vertices in a row have the same Lorentz norm. The
homogeneous sum (before projective normalization) therefore gives the
hyperbolic barycenter of this vertex orbit. -/
theorem vertex_center (q : Fin 56) (r k : Fin 4) :
    hom (vertex q r).val k = (total q r k:ℝ) / total q r 3 := by
  have c := of_decide_eq_true (checkedRows q r).1
  have t : (corners q r 3:ℝ) ≠ 0 := by exact_mod_cast ((validSimplex q).future r).ne'
  have t' : (total q r 3:ℝ) ≠ 0 := by exact_mod_cast c.1.ne'
  rw [show hom (vertex q r).val = _ from (simplex q).point_hom (validSimplex q) r]
  apply (div_eq_div_iff t t').mpr
  exact_mod_cast (c.2 k).symm

private theorem eval_sum (l : R4) (vs : List Z4) :
    linear l (fun k => (((vs.map (fun v => v k)).sum : Int):ℝ)) =
      (vs.map (fun v => linear l (fun k => (v k:ℝ)))).sum := by
  induction vs with
  | nil => simp [linear]
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add]
    unfold linear at ih ⊢
    simp_rw [mul_add]; rw [Finset.sum_add_distrib,ih]

theorem rank_center_in_hull (q : Fin 56) (r : Fin 4) : vertex q r ∈ hull (subSites q r) := by
  intro l le
  rw [funext (vertex_center q r),linear_scale]
  have time : 0 < (total q r 3:ℝ) := by exact_mod_cast (of_decide_eq_true (checkedRows q r).1).1
  apply div_nonpos_of_nonpos_of_nonneg _ time.le
  have nonpos (z : Z3) (hz : z ∈ chain q r) : linear l (fun k => (image q z k:ℝ)) ≤ 0 := by
    have mem := (List.mem_filter.mp hz).1
    have b := le (modelPoint q z mem) ⟨z,mem,hz,rfl⟩
    have hh : hom (modelPoint q z mem).val = fun k => (image q z k:ℝ)/image q z 3 :=
      funext (placedHom (physical.motions _) _ z mem)
    rw [hh,linear_scale] at b
    simpa using (div_le_iff₀ (by exact_mod_cast rawTime_pos (physical.motions _) _ z mem)).mp b
  have sum_nonpos (xs : List ℝ) (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih => exact add_nonpos (h x (by simp)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
  have eq := eval_sum l ((chain q r).map (image q))
  simpa only [List.map_map,Function.comp_def,total] using
    (eq.trans_le (sum_nonpos _ (fun v hv => by
      obtain ⟨raw,hm,ev⟩ := List.mem_map.mp hv
      obtain ⟨z,hz,er⟩ := List.mem_map.mp hm
      simpa [← ev,← er] using nonpos z hz)))

theorem subSites_le (q : Fin 56) (r : Fin 4) : subSites q r ⊆ placedSeeds physical (owner q) := by
  rintro _ ⟨z,hz,_,rfl⟩
  exact ⟨placedSite _ z hz,⟨z,hz,rfl⟩,rfl⟩

theorem corner_in_owner (q : Fin 56) (r : Fin 4) : vertex q r ∈ markedCell q := by
  rw [markedCell,rootCell,cellHull]
  intro l bound
  exact rank_center_in_hull q r l (fun z hz => bound z (subSites_le q r hz))

theorem prototype_inside (q : Fin 56) : (simplex q).body ⊆ markedCell q := by
  rw [(simplex q).body_hull (validSimplex q),markedCell,rootCell,cellHull]
  intro p hp l le
  exact hp l (by
    rintro _ ⟨j,rfl⟩
    have h := corner_in_owner q j
    rw [markedCell,rootCell,cellHull] at h
    exact h l le)

private theorem vertex_score (f q : Fin 56) (r : Fin 4) :
    setup0.fan.score f (flat (vertex q r)) =
    (Setup.evalN (setup0.fan.normal f) (corners q r):ℝ) /
      ((corners q r 3:ℝ)*setup0.fan.height f) := by
  have pos : (corners q r 3:ℝ) ≠ 0 := by exact_mod_cast ((validSimplex q).future r).ne'
  have ht : (setup0.fan.height f:ℝ) ≠ 0 := by exact_mod_cast (SiteFan.cert0.positive f).ne'
  change ((_*((corners q r 0:ℝ)/corners q r 3) + _*((corners q r 1:ℝ)/corners q r 3)) +
    _*((corners q r 2:ℝ)/corners q r 3)) / _ = _
  simp only [Setup.evalN,Int.cast_add,Int.cast_mul,castV]; field_simp

theorem unique_owner (q f : Fin 56) : (simplex q).body ⊆ rootCell f ↔ f = owner q := by
  constructor
  · intro subs
    by_contra different
    have cone := insideCone physical SiteFan.cert0 f (subs ((simplex q).point_mem (validSimplex q) 3))
    have mx := (setup0.fan.mem_cone_iff_max SiteFan.cert0 f _).mp cone (owner q)
    change setup0.fan.score (owner q) (flat (vertex q 3)) ≤ setup0.fan.score f (flat (vertex q 3)) at mx
    rw [vertex_score,vertex_score] at mx
    have ht : 0 < (corners q 3 3:ℝ) := by exact_mod_cast (validSimplex q).future 3
    have h1 : 0 < (setup0.fan.height (owner q):ℝ) := by exact_mod_cast SiteFan.cert0.positive (owner q)
    have h2 : 0 < (setup0.fan.height f:ℝ) := by exact_mod_cast SiteFan.cert0.positive f
    rw [div_le_div_iff₀ (mul_pos ht h1) (mul_pos ht h2)] at mx
    let a : ℝ := Setup.evalN (setup0.fan.normal f) (corners q 3)
    let b : ℝ := Setup.evalN (setup0.fan.normal (owner q)) (corners q 3)
    have strict : a * setup0.fan.height (owner q) < b * setup0.fan.height f := by
      dsimp [a,b]; exact_mod_cast of_decide_eq_true (centers_checked q) f different
    change b * (_ * _) ≤ a * (_ * _) at mx
    nlinarith only [mx,mul_lt_mul_of_pos_left strict ht]
  · rintro rfl; exact prototype_inside q

#print axioms vertex_center
#print axioms rank_center_in_hull
#print axioms unique_owner
end Census.OneCap.Physical
