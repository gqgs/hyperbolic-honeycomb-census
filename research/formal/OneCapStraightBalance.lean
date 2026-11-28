import OneCapStraightRays
import OneCapStraightFrames
import OneCapCoarseEligible

/-! Ambient metric and model-corner characterization of the asymmetric
straight continuations, uniform over both endpoint systems. -/
namespace Census.OneCap.Straight
open Geometry Projective SiteSolids PrimalOrbit Physical Set Coarse

theorem adjacent_ray {e : Fin 2} (star : OriginStar e) (y : Point) :
    Adjacent (family e 0) origin y ↔ ∃ d : Dir, y = sitePoint d := by
  constructor
  · rintro ⟨dist,A,mem,k,root,other⟩
    obtain ⟨g,copy,z,source,atOrigin⟩ := root
    have contains : origin ∈ A := copy ▸ ⟨z,seedSolid source,atOrigin⟩
    obtain ⟨f,rfl⟩ := (star A).mp ⟨mem,contains⟩
    have placed : modelCopy (rootCell f) (setup0.kind f) (motion physical f) := rfl
    exact root_cell_ray (((intrinsicCorners placed k y).mp other).2) dist
  · rintro ⟨d,rfl⟩
    let f := (dir_seed d).choose
    have atRoot := seed_zero physical f
    have atEnd := (site_info d).1
    exact ⟨(site_info d).2.2,rootCell f,Root.every_rootCell e f,setup0.kind f,
      (intrinsicCorners (show modelCopy (rootCell f) (setup0.kind f) (motion physical f) from rfl)
        _ _).mpr ⟨rfl,atRoot⟩,
      (intrinsicCorners (show modelCopy (rootCell f) (setup0.kind f) (motion physical f) from rfl)
        _ _).mpr ⟨rfl,atEnd⟩⟩

theorem extends_root {e : Fin 2} (star : OriginStar e) (d : Dir) :
    Extends (family e 0) (sitePoint d) origin ↔ straightAt d = true := by
  constructor
  · rintro ⟨z,hz,dist⟩
    obtain ⟨s,rfl⟩ := (adjacent_ray star z).mp hz
    exact decide_eq_true ⟨s,(straight_dist d s).mp dist⟩
  · intro h
    obtain ⟨s,hs⟩ := of_decide_eq_true h
    exact ⟨sitePoint s,(adjacent_ray star _).mpr ⟨s,rfl⟩,(straight_dist d s).mpr hs⟩

theorem extends_remote {e : Fin 2} (star : OriginStar e) (d : Dir) :
    Extends (family e 0) origin (sitePoint d) ↔ straightAt (backDir e d) = true := by
  let u := crossed e d
  let g := (models e).motion u.val.2
  have map : maps g (family e 0) (family e 0) := reached_maps u
  have eq := extends_iff map (sitePoint (backDir e d)) origin
  change Extends _ (u.val.2.val (sitePoint (backDir e d))) (u.val.2.val origin) ↔ _ at eq
  rw [(cross_points e d).2,(cross_points e d).1] at eq
  exact eq.trans (extends_root star _)

theorem balance_zero (star : OriginStar 0) : rootBalanced (family 0 0) := by
  intro y adj
  obtain ⟨d,rfl⟩ := (adjacent_ray star y).mp adj
  rw [extends_remote star,extends_root star,← matches_zero d]

theorem unbalance_one (star : OriginStar 1) : ¬ rootBalanced (family 1 0) := by
  intro h
  have both := h (sitePoint 1) ((adjacent_ray star _).mpr ⟨1,rfl⟩)
  rw [extends_remote star,extends_root star] at both
  exact mismatch_one (Bool.eq_iff_iff.mpr both.symm)


/-- Actual distinct geometric origins of one-ended straight continuations
among the thirty edges incident at the distinguished site. -/
def Asymmetric (X : Family) (y : Point) :=
  Adjacent X origin y ∧ ¬ (Extends X origin y ↔ Extends X y origin)

theorem asymm_dir {e : Fin 2} (star : OriginStar e) (d : Dir) :
    Asymmetric (family e 0) (sitePoint d) ↔ straightAt d ≠ straightAt (backDir e d) := by
  have adj := (adjacent_ray star _).mpr ⟨d,rfl⟩
  rw [Asymmetric, and_iff_right adj,extends_remote star,extends_root star]
  exact not_congr (iff_comm.trans Bool.eq_iff_iff.symm)

theorem asymmetric_incidence (e : Fin 2) (star : OriginStar e) :
    Nonempty ({y : Point // Asymmetric (family e 0) y} ≃ Fin (if e=0 then 0 else 6)) := by
  let send : {d : Dir // straightAt d ≠ straightAt (backDir e d)} →
      {y : Point // Asymmetric (family e 0) y} :=
    fun d => ⟨sitePoint d.val, (asymm_dir star d.val).mpr d.property⟩
  have injective : Function.Injective send := fun x y eq =>
    Subtype.ext (point_inj (congrArg Subtype.val eq))
  have surjective : Function.Surjective send := by
    rintro ⟨y,hy⟩
    obtain ⟨d,rfl⟩ := (adjacent_ray star _).mp hy.1
    exact ⟨⟨d,(asymm_dir star _).mp hy⟩,rfl⟩
  have number : Fintype.card {d : Dir // straightAt d ≠ straightAt (backDir e d)} =
      (if e=0 then 0 else 6) := by fin_cases e <;> decide +kernel
  exact ⟨(Equiv.ofBijective send ⟨injective,surjective⟩).symm.trans (Fintype.equivFinOfCardEq number)⟩

#print axioms asymmetric_incidence

#print axioms adjacent_ray
#print axioms balance_zero
#print axioms unbalance_one
end Census.OneCap.Straight
