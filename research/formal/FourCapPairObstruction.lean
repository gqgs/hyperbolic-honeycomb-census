import FourCapChamber
import WaterObstruction

/-! A two-site obstruction to embedding the four-cap reflection orbit in the
actual Waterman site set. It applies to every ambient motion, of either sign. -/
namespace Census.FourCap
open Geometry Projective

noncomputable def witnessA : Point := (mirror 0).toEquiv origin
noncomputable def witnessB : Point := (mirror 3).toEquiv witnessA

private theorem mirrorImage (i : Fin 6) (p : Point) :
    ((mirror i).toEquiv p).val =
      let a := fun j => 9 * hom p.val j + (offset i j : ℝ) * gap i p
      ⟨a 0 / a 3, a 1 / a 3, a 2 / a 3⟩ := by
  change affine (mv (mirrorMat i) (hom p.val)) = _
  simp only [affine,mirror_step]

theorem witnessA_coordinates : witnessA.val = ⟨7/24,4/24,4/24⟩ := by
  rw [witnessA,mirrorImage]
  have ga : gap 0 origin = 3 := by simp [gap,origin]
  rw [ga]
  change V.mk ((9*0 + (7:Int)*3)/(9*1 + (21:Int)*3))
    ((9*0 + (4:Int)*3)/(9*1 + (21:Int)*3)) ((9*0 + (4:Int)*3)/(9*1 + (21:Int)*3)) = _
  norm_num

theorem witnessB_coordinates : witnessB.val = ⟨7/24,-4/24,-4/24⟩ := by
  rw [witnessB,mirrorImage]
  have gb : gap 3 witnessA = 1 := by norm_num [gap,witnessA_coordinates]
  rw [gb,witnessA_coordinates]
  change V.mk ((9*(7/24) + (0:Int)*1)/(9*1 + (0:Int)*1))
    ((9*(4/24) + (-3:Int)*1)/(9*1 + (0:Int)*1))
    ((9*(4/24) + (-3:Int)*1)/(9*1 + (0:Int)*1)) = _
  norm_num

theorem witness_distance : coshSq witnessA witnessB = (457/9:ℝ)^2 := by
  norm_num [coshSq,witnessA_coordinates,witnessB_coordinates,V.dot]

theorem witness_distances_from_origin :
    coshSq origin witnessA = 64 ∧ coshSq origin witnessB = 64 := by
  norm_num [coshSq,origin,witnessA_coordinates,witnessB_coordinates,V.dot]

theorem witnesses_exclude_waterman (g : Motion) :
    ¬ (site Waterman.family (g.toEquiv witnessA) ∧ site Waterman.family (g.toEquiv witnessB)) := by
  rintro ⟨ha,hb⟩
  obtain ⟨s,hs⟩ := Waterman.siteLocated ha
  obtain ⟨t,ht⟩ := Waterman.siteLocated hb
  have eq := g.metric witnessA witnessB
  rw [← hs,← ht,Waterman.distanceSites,witness_distance] at eq
  let n := Waterman.pair s.val t.val
  change (n : ℝ)^2 = (457/9 : ℝ)^2 at eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with pos|neg
  · have cross : (9:ℝ)*n = 457 := by linarith only [pos]
    have z : 9*n = 457 := by exact_mod_cast cross
    omega
  · have cross : (9:ℝ)*n = -457 := by linarith only [neg]
    have z : 9*n = -457 := by exact_mod_cast cross
    omega

theorem witness_family_obstruction {X : Family} (ha : site X witnessA) (hb : site X witnessB) :
    ¬ ∃ g : Motion, maps g X Waterman.family := by
  rintro ⟨g,gm⟩
  have imageSite {x} (h : site X x) : site Waterman.family (g.toEquiv x) := by
    obtain ⟨c,hc,k,hk⟩ := h
    exact ⟨g.toEquiv '' c,(gm c).mp hc,k,corner_transport hk⟩
  exact witnesses_exclude_waterman g ⟨imageSite ha,imageSite hb⟩

#print axioms witness_distance
#print axioms witness_family_obstruction
end Census.FourCap
