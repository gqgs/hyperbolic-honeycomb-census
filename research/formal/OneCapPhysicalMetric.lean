import OneCapPhysicalFaces
namespace Census.OneCap.Physical
open Geometry Projective SiteSolids
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer Lorentz inner product in the seven-scaled Klein chart. -/
def ip4 (a b : Z4) : Int :=
  a 3*b 3-7*(a 0*b 0+a 1*b 1+a 2*b 2)

private theorem intForm (a b : Z4) :
    form (fun k => (a k:ℝ)) (fun k => (b k:ℝ)) = (ip4 a b:ℝ) := by
  simp only [form, Fin.sum_univ_four]
  change ((-7:Int):ℝ)*_ * _+((-7:Int):ℝ)*_*_+((-7:Int):ℝ)*_*_+((1:Int):ℝ)*_*_ = _
  simp [ip4]; ring

theorem score_homogeneous {p q : Point} {a b : Z4}
    (ap : ∀ k, hom p.val k = (a k:ℝ)/a 3) (bp : ∀ k, hom q.val k = (b k:ℝ)/b 3)
    (atime : 0 < a 3) (btime : 0 < b 3) :
    coshSq p q = (ip4 a b:ℝ)^2 / ((ip4 a a:ℝ) * ip4 b b) := by
  have az : (a 3:ℝ) ≠ 0 := by exact_mod_cast atime.ne'
  have bz : (b 3:ℝ) ≠ 0 := by exact_mod_cast btime.ne'
  unfold coshSq; simp only [← form_hom,funext ap,funext bp,form_scale,intForm]
  field_simp [az,bz]

def distanceCheck (q : Fin 56) (r : Fin 4) :=
  let scan := chain q r
  let first := image q scan.head!
  scan.all (fun z =>
    let v := image q z
    decide (ip4 (corners q r) v = ip4 (corners q r) first ∧ ip4 v v = ip4 first first))

theorem distances_checked (q : Fin 56) (r : Fin 4) : distanceCheck q r = true := by
  fin_cases q <;> decide +revert +kernel

/-- The marked center lies on its actual support face and is equidistant
from every vertex of that face. In rank one this is the metric midpoint. -/
theorem circumcenter (q : Fin 56) (r : Fin 4) :
    vertex q r ∈ rankedFace q r ∧
    ∀ x ∈ subSites q r, ∀ y ∈ subSites q r,
      coshSq (vertex q r) x = coshSq (vertex q r) y := by
  refine ⟨rank_center_in_hull q r,?_⟩
  rintro x ⟨s,hs,ss,rfl⟩ y ⟨t,ht,st,rfl⟩
  have on s hs := of_decide_eq_true (List.all_eq_true.mp (distances_checked q r) s hs)
  have a := on s ss
  have b := on t st
  let c := corners q r
  have center : ∀ k, hom (vertex q r).val k = (c k:ℝ)/c 3 := congrFun ((simplex q).point_hom (validSimplex q) r)
  have sc z (hz : z ∈ sites (kind q)) : coshSq (vertex q r) (modelPoint q z hz) =
      (ip4 c (image q z):ℝ)^2 / ((ip4 c c:ℝ) * ip4 (image q z) (image q z)) :=
    score_homogeneous center (placedHom (physical.motions _) _ z hz) ((validSimplex q).future r)
      (rawTime_pos (physical.motions _) _ z hz)
  rw [sc,sc]
  change ip4 c _ = _ ∧ _ at a b
  rw [a.1,b.1,a.2,b.2]

theorem ordered_edge (q : Fin 56) (i : Fin 3) :
    ∃ z, ∃ hz : z ∈ sites (kind q),
      flat (modelPoint q z hz) = (1/24:ℝ) • SiteFan.castV (ray q i) ∧
      coshSq origin (modelPoint q z hz) = 64 ∧
      ∀ j : Fin 3, z ∈ chain q j.succ ↔ i.val ≤ j.val := by
  obtain ⟨_,rays⟩ := of_decide_eq_true (actual_rays q)
  obtain ⟨z,mem,coords,inc⟩ := rays i
  have hz := ((selected_iff _ _ _).mp mem).1
  have rayCoord : flat (modelPoint q z hz) = (1/24:ℝ) • SiteFan.castV (ray q i) := by
    rw [show flat (modelPoint q z hz) = _ from transformed physical _ hz]
    obtain ⟨a,b,c⟩ := coords
    have ht : 0 < image q z 3 := rawTime_pos (physical.motions (owner q)) _ z hz
    have aux (s t n : Int) (pos : 0 < n) (h : 24*s=t*n) :
        (s:ℝ)/n=(1/24:ℝ)*t := by
      apply (div_eq_iff (ne_of_gt (by exact_mod_cast pos : (0:ℝ)<n))).mpr
      have e : (24:ℝ)*s=(t:ℝ)*n := by exact_mod_cast h
      linarith
    exact Prod.ext (aux _ _ _ ht a) (Prod.ext (aux _ _ _ ht b) (aux _ _ _ ht c))
  obtain ⟨y,_,same,edge,_⟩ := edges0 (owner q) (slot q i)
  have eq : modelPoint q z hz = y := flat_inj (rayCoord.trans same.symm)
  exact ⟨z,hz,rayCoord,eq.symm ▸ edge,inc⟩

theorem root_vertex (q : Fin 56) : vertex q 0 = origin := by
  have cert : ∀ (q : Fin 56) (k : Fin 4), corners q 0 k = four (0:Int) 0 0 1 k := by decide +kernel
  have e (k : Fin 4) := congrFun ((simplex q).point_hom (validSimplex q) 0) k
  change ∀ k : Fin 4, hom (vertex q 0).val k = (corners q 0 k:ℝ)/corners q 0 3 at e
  simp only [cert] at e
  have hx := e 0
  have hy := e 1
  have hz := e 2
  change (vertex q 0).val.x = ((0:Int):ℝ)/((1:Int):ℝ) at hx
  change (vertex q 0).val.y = ((0:Int):ℝ)/((1:Int):ℝ) at hy
  change (vertex q 0).val.z = ((0:Int):ℝ)/((1:Int):ℝ) at hz
  norm_num at hx hy hz
  exact flat_inj (Prod.ext hx (Prod.ext hy hz))

/-- Rank one is the equidistant point of the actual length-cosh-eight edge. -/
theorem metric_midpoint (q : Fin 56) : ∃ b ∈ subSites q 1, coshSq origin b = 64 ∧
    vertex q 1 ∈ rankedFace q 1 ∧ coshSq (vertex q 1) origin = coshSq (vertex q 1) b := by
  obtain ⟨z,hz,_,edge,inc⟩ := ordered_edge q 0
  have atB : modelPoint q z hz ∈ subSites q 1 := ⟨z,hz,(inc 0).mpr (by decide),rfl⟩
  have atO : origin ∈ subSites q 1 := by
    rw [selected_points]
    refine ⟨seed_zero physical (owner q),?_⟩
    rw [affineLinear]
    change _*0+_*0+_*0+0=0
    ring
  exact ⟨_,atB,edge,(circumcenter q 1).1,(circumcenter q 1).2 _ atO _ atB⟩

#print axioms metric_midpoint

#print axioms ordered_edge

#print axioms circumcenter
end Census.OneCap.Physical
