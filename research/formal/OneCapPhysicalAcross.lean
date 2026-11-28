import OneCapPhysicalMoves
namespace Census.OneCap.Physical
open Geometry Projective SiteSolids PrimalOrbit Set
set_option maxRecDepth 130000
set_option maxHeartbeats 0

private def acrossOK (e : Fin 2) (q : Fin 56) :=
  let n := next e q 3
  let m := shiftMat e q 3
  (sites (kind n)).all (fun z => decide (0 ≤ Setup.evalN (normal q 2) (imv m (image n z)))) &&
    decide (0 < Setup.evalN (normal q 2) (imv m (corners n 3)))
private theorem across_checked (e : Fin 2) (q : Fin 56) : acrossOK e q = true := by
  fin_cases e <;> fin_cases q <;> decide +kernel

private theorem moved_rep {P : Placement} (v : P.Valid) {x : Point} {a : Z4} (src : Represents x a) :
    Represents ((P.motion v).toEquiv x) (imv P.forward a) := by
  have t := time_pos v.forwardSim x
  have eq : mv P.forward (hom x.val) 3 = (imv P.forward a 3:ℝ)/a 3 := by
    unfold mv imv
    simp_rw [src.2,div_eq_mul_inv,← mul_assoc]
    push_cast
    rw [Finset.sum_mul]
  rw [eq] at t
  have pos : 0 < imv P.forward a 3 := by
    exact_mod_cast (div_pos_iff_of_pos_right (show 0 < (a 3:ℝ) by exact_mod_cast src.1)).mp t
  exact represents_act v.forwardSim src ⟨pos,fun _ => rfl⟩

private theorem support_rep (q : Fin 56) {x : Point} {a : Z4} (rep : Represents x a) :
    linear (support q 2) (hom x.val) = (Setup.evalN (normal q 2) a:ℝ) / a 3 := by
  rw [funext rep.2,linear_scale]; congr 1
  simp only [linear,Fin.sum_univ_four]
  change ((normal q 2).1:ℝ)*_ + ((normal q 2).2.1:ℝ)*_ + ((normal q 2).2.2:ℝ)*_ + 0*_ = _
  simp [Setup.evalN]

private theorem target_nonpositive {q : Fin 56} {x : Point} (hx : x ∈ markedCell q) :
    linear (support q 2) (hom x.val) ≤ 0 := by
  rw [markedCell,rootCell,cellHull] at hx
  exact hx _ (fun _ hy => seed_support q 2 hy)

private theorem neighbor_nonnegative (e : Fin 2) (q : Fin 56) {x : Point}
    (hx : x ∈ (mapFrame (index e q 3)).val '' markedCell (next e q 3)) :
    0 ≤ linear (support q 2) (hom x.val) := by
  let n := next e q 3
  let g := mapFrame (index e q 3)
  change x ∈ ((placement _).motion (validPlacement (index e q 3))).toEquiv '' markedCell n at hx
  rw [markedCell,rootCell,cellHull,Projective.image_hull] at hx
  have neg (v : R4) : linear (fun k => -support q 2 k) v = -linear (support q 2) v := by
    simp [linear,neg_mul,Finset.sum_neg_distrib]
  have test := hx (fun k => -support q 2 k) (by
    rintro _ ⟨_,⟨y,⟨z,hz,eq⟩,rfl⟩,rfl⟩
    have ey : y=placedSite _ z hz := Subtype.ext eq
    subst y
    have rep0 : Represents (modelPoint n z hz) (image n z) :=
      ⟨rawTime_pos (physical.motions _) _ z hz,placedHom (physical.motions _) _ z hz⟩
    have rep := moved_rep (validPlacement (index e q 3)) rep0
    rw [neg,neg_nonpos]
    apply LE.le.trans_eq _ (support_rep q rep).symm
    apply div_nonneg _ (by exact_mod_cast rep.1.le)
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (across_checked e q)).1 z hz))
  rw [neg] at test; linarith

theorem neighbor_distinct (e : Fin 2) (q : Fin 56) :
    (mapFrame (index e q 3)).val '' markedCell (next e q 3) ≠ markedCell q := by
  let n := next e q 3
  have rep : Represents (vertex n 3) (corners n 3) :=
    ⟨(validSimplex n).future 3,congrFun ((simplex n).point_hom (validSimplex n) 3)⟩
  have nextRep := moved_rep (validPlacement (index e q 3)) rep
  intro eq
  have inTarget : (mapFrame (index e q 3)).val (vertex n 3) ∈ markedCell q := eq ▸
    (mem_image_of_mem _ (corner_in_owner n 3))
  have upper := target_nonpositive inTarget
  have upper' := (support_rep q nextRep).symm.trans_le upper
  have positive := of_decide_eq_true (Bool.and_eq_true_iff.mp (across_checked e q)).2
  exact (not_lt_of_ge upper') (div_pos (by exact_mod_cast positive) (by exact_mod_cast nextRep.1))

/-- The rank-three neighbor meets the root-side model solid in the entire
marked polygon, with supporting halfspaces on opposite sides. -/
theorem across_intersection (e : Fin 2) (q : Fin 56) :
    markedCell q ∩ ((mapFrame (index e q 3)).val '' markedCell (next e q 3)) = rankedFace q 2 := by
  ext x; constructor
  · rintro ⟨hx,hy⟩
    rw [rankedFace_eq]
    exact ⟨hx,le_antisymm (target_nonpositive hx) (neighbor_nonnegative e q hy)⟩
  · intro hx
    have first := ((rankedFace_eq q 2) ▸ hx).1
    rw [← move_rankedFace e q 3 2 (by decide)] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨first,_,((rankedFace_eq _ 2) ▸ hy).1,rfl⟩

#print axioms neighbor_distinct
#print axioms across_intersection
end Census.OneCap.Physical
