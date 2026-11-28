import OneCapPhysicalModel
namespace Census.OneCap.Physical
open Geometry Projective SiteSolids SiteFan Set
set_option maxRecDepth 130000
set_option maxHeartbeats 0

noncomputable def support (q : Fin 56) (r : Fin 4) : R4 :=
  four (normal q r).1 (normal q r).2.1 (normal q r).2.2 0

private theorem eval_image (q : Fin 56) (r : Fin 4) (z : Z3) :
    linear (support q r) (fun k => (image q z k:ℝ)) = (level q r z:ℝ) := by
  simp only [linear,Fin.sum_univ_four]
  change ((normal q r).1:ℝ)*_ + ((normal q r).2.1:ℝ)*_ + ((normal q r).2.2:ℝ)*_ + 0*_ = _
  simp [level,Setup.evalN]

theorem level_actual (q : Fin 56) (r : Fin 4) (z : Z3) (hz : z ∈ sites (kind q)) :
    linear (support q r) (hom (modelPoint q z hz).val) = (level q r z:ℝ) / image q z 3 := by
  have hh : hom (modelPoint q z hz).val = fun k => (image q z k:ℝ)/image q z 3 :=
    funext (placedHom (physical.motions _) _ z hz)
  rw [hh,linear_scale,eval_image]

theorem selected_iff (q : Fin 56) (r : Fin 4) (z : Z3) :
    z ∈ chain q r ↔ z ∈ sites (kind q) ∧ level q r z = 0 := by simp [chain]

theorem seed_support (q : Fin 56) (r : Fin 4) {x : Point} (hx : x ∈ placedSeeds physical (owner q)) :
    linear (support q r) (hom x.val) ≤ 0 := by
  obtain ⟨y,⟨z,hz,ey⟩,rfl⟩ := hx
  have eq : y = placedSite _ z hz := Subtype.ext ey
  subst y
  change linear (support q r) (hom (modelPoint q z hz).val) ≤ 0
  rw [level_actual]
  apply div_nonpos_of_nonpos_of_nonneg
  · exact_mod_cast (checkedRows q r).2 z hz
  · exact_mod_cast (rawTime_pos (physical.motions _) _ z hz).le

theorem selected_points (q : Fin 56) (r : Fin 4) :
    subSites q r = {p | p ∈ placedSeeds physical (owner q) ∧ linear (support q r) (hom p.val) = 0} := by
  ext p; constructor
  · intro hp
    refine ⟨subSites_le q r hp,?_⟩
    obtain ⟨z,hz,hs,rfl⟩ := hp
    rw [level_actual,(selected_iff q r z).mp hs |>.2]; simp
  · rintro ⟨⟨y,⟨z,hz,eq⟩,rfl⟩,zero⟩
    have ey : y = placedSite _ z hz := Subtype.ext eq
    subst y
    have ht : (image q z 3:ℝ) ≠ 0 := by exact_mod_cast (rawTime_pos (physical.motions _) _ z hz).ne'
    change linear _ (hom (modelPoint q z hz).val) = 0 at zero
    rw [level_actual,div_eq_zero_iff] at zero
    have e : level q r z = 0 := by exact_mod_cast zero.resolve_right ht
    exact ⟨z,hz,(selected_iff q r z).mpr ⟨hz,e⟩,rfl⟩

def rankedFace (q : Fin 56) (r : Fin 4) := hull (subSites q r)

theorem rankedFace_eq (q : Fin 56) (r : Fin 4) :
    rankedFace q r = {x | x ∈ markedCell q ∧ linear (support q r) (hom x.val) = 0} := by
  have fin : (placedSeeds physical (owner q)).Finite := (finiteModelSites _).image _
  ext x; constructor
  · intro hx
    have horiz : ∀ y ∈ subSites q r, linear (support q r) (hom y.val) = 0 :=
      fun y hy => ((selected_points q r) ▸ hy).2
    have up := hx (support q r) (fun y hy => (horiz y hy).le)
    have neg (v : R4) : linear (fun i => -support q r i) v = -linear (support q r) v := by
      simp [linear,neg_mul,Finset.sum_neg_distrib]
    have down := hx (fun i => -support q r i) (fun y hy => by rw [neg,horiz y hy]; simp)
    rw [neg] at down
    refine ⟨?_,by linarith⟩
    rw [markedCell,rootCell,cellHull]
    exact fun l bound => hx l (fun y hy => bound y (subSites_le q r hy))
  · rintro ⟨hx,eq⟩
    rw [markedCell,rootCell,cellHull] at hx
    rw [rankedFace,selected_points]
    exact exposed_vertices _ fin (support q r) (fun _ hy => seed_support _ _ hy) hx eq

private theorem proper_check : ∀ (q : Fin 56) (j : Fin 3),
    Setup.evalN (normal q j.castSucc) (corners q 3) < 0 := by decide +kernel

theorem proper_face (q : Fin 56) (j : Fin 3) : Geometry.face (markedCell q) (rankedFace q j.castSucc) := by
  let r := j.castSucc
  have c0 := rank_center_in_hull q r
  refine ⟨⟨vertex q r,c0⟩,?_,?_⟩
  · intro eq
    have mem := corner_in_owner q 3
    rw [← eq,rankedFace_eq] at mem
    have zero := mem.2
    have homC := (simplex q).point_hom (validSimplex q) 3
    change hom (vertex q 3).val = _ at homC
    rw [homC,linear_scale] at zero
    have t : 0 < (corners q 3 3:ℝ) := by exact_mod_cast (validSimplex q).future 3
    have gap : linear (support q r) (fun i => (corners q 3 i:ℝ)) < 0 := by
      simp only [linear,Fin.sum_univ_four]
      change ((normal q r).1:ℝ)*_ + ((normal q r).2.1:ℝ)*_ + ((normal q r).2.2:ℝ)*_ + 0*_ < 0
      simpa [Setup.evalN] using (show (Setup.evalN (normal q r) (corners q 3):ℝ) < 0 by exact_mod_cast proper_check q j)
    exact (div_neg_of_neg_of_pos gap t).ne zero
  · let a := support q r
    refine ⟨V.mk (a 0) (a 1) (a 2),-(a 3),?_,?_⟩
    · intro x hx
      rw [markedCell,rootCell,cellHull] at hx
      have le := hx a (fun _ hy => seed_support q r hy)
      rw [affineLinear] at le; linarith
    · rw [rankedFace_eq]; ext x
      change (_ ∧ linear a _ = 0) ↔ _
      rw [affineLinear]; constructor <;> rintro ⟨mem,e⟩ <;> exact ⟨mem,by linarith⟩

theorem full_face (q : Fin 56) : rankedFace q 3 = markedCell q := by
  rw [rankedFace,markedCell,rootCell,cellHull]
  congr 1; ext p; constructor
  · exact fun hp => subSites_le q 3 hp
  · rintro ⟨y,⟨z,hz,eq⟩,rfl⟩
    have e : y = placedSite _ z hz := Subtype.ext eq
    subst y
    exact ⟨z,hz,(chain_shape q).2.2.2.1 ▸ hz,rfl⟩

theorem actual_rays (q : Fin 56) : rankShape q = true := by fin_cases q <;> decide +kernel

#print axioms proper_face
#print axioms actual_rays
end Census.OneCap.Physical
