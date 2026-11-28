import FlagStarSeparators

/-! A coherent structural proof of coverage by the finite tangent cones.
Maximize an affine functional over the rows. Across each incident facet
the difference to one competitor has strictly positive value on the removed
corner and zero on each retained corner, hence tests its signed side. -/
namespace Census.FlagStarArithmetic
open Geometry Projective KleinFlagSimplex
variable {J : Type*}

structure ScoreCover (F : J → Data) (a : Fin 4) where
  weight : J → Z4
  across : J → Other a → J
  valid : ∀ i, (F i).Valid
  zero : ∀ i (r : Other a) t, t ≠ r.val →
    atCorner (F i) (fun h => weight i h - weight (across i r) h) t = 0
  strict : ∀ i (r : Other a),
    0 < atCorner (F i) (fun h => weight i h - weight (across i r) h) r.val

theorem ScoreCover.covers {F : J → Data} {a : Fin 4} [Finite J] [Nonempty J]
    (s : ScoreCover F a) (p : Point) : ∃ i, p ∈ tangent (F i) a := by
  classical
  letI := Fintype.ofFinite J
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => eval (s.weight j) p) Finset.univ_nonempty
  refine ⟨i,?_⟩
  intro r
  let d : Z4 := fun h => s.weight i h - s.weight (s.across i r) h
  have delta : 0 ≤ eval d p := by
    have v := sub_nonneg.mpr (hi (s.across i r) (Finset.mem_univ _))
    simpa only [d,eval,linear,Int.cast_sub,sub_mul,Finset.sum_sub_distrib] using v
  rw [expandRow _ (s.valid i) d, Finset.sum_eq_single r.val] at delta
  · have pos : (0:ℝ) < atCorner (F i) d r.val := by exact_mod_cast s.strict i r
    have c := nonneg_of_mul_nonneg_left delta pos
    by_contra! neg
    exact (not_lt_of_ge c) (div_neg_of_neg_of_pos neg (by exact_mod_cast (s.valid i).positive))
  · intro t _ ht
    simp [d,s.zero i r t ht]
  · simp

#print axioms ScoreCover.covers
end Census.FlagStarArithmetic
