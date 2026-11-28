import FourCapPrimalRegister

/-! Rooted flags which have the same ordered Gram tag can still be distinct.
The number of perpendicular directions in the entire 30-point link
distinguishes the three types of edge direction, including under improper
isometries. The resulting signature separates all fourteen flag orbits. -/
namespace Census.FourCapPrimal
open Geometry Projective PrimalOrbit
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def inner (a b : Fin 30) := Links.dot (linkRay a) (linkRay b)
def perpendicular (a : Fin 30) := Fintype.card {b : Fin 30 // inner a b = 0}
def degreeTable : Array Nat := #[4,0,0,2,2,2,2,0,0,0,0,2,2,4,4,4,4,2,2,0,0,0,0,2,2,2,2,0,0,4]
def degree (a : Fin 30) := degreeTable[a.val]!
theorem degree_exact : ∀ a, degree a = perpendicular a := by decide +kernel
def sig (a : RootFlag) := metricTag a +
  8*(degree (rayOf a 0) + 5*(degree (rayOf a 1)+5*degree (rayOf a 2)))
def labelsig (t : Fin 14) := (#[436,114,513,564,882,83,405,6,176,579,816,17,901,502] : Array Nat)[t.val]!

theorem sig_exact (a : RootFlag) : sig a=labelsig (mark a) := by
  have h : ∀ b : Fin 21, block (fun x => decide (sig x = labelsig (mark x))) b = true := by
    intro b; fin_cases b <;> decide +kernel
  exact of_decide_eq_true (full h a)
theorem sig_injective : Function.Injective labelsig := by decide +kernel

theorem distance_inner (a b : Fin 30) : coshSq (neighbor a) (neighbor b) =
    (64 - 7*(inner a b : ℝ)/9)^2 := by
  have pair : (edgeV a).dot (edgeV b) = (inner a b : ℝ)/576 := by
    unfold inner Links.dot V.dot edgeV
    push_cast; ring
  change (1-7*(edgeV a).dot (edgeV b))^2 /
    ((1-7*(edgeV a).dot (edgeV a))*(1-7*(edgeV b).dot (edgeV b))) = _
  rw [pair,edgeDot,edgeDot]; ring

theorem inner_of_distance {a b c d : Fin 30}
    (h : coshSq (neighbor a) (neighbor b) = coshSq (neighbor c) (neighbor d)) :
    inner a b = inner c d := by
  rw [distance_inner,distance_inner] at h
  have bounded : ∀ u v : Fin 30, inner u v ≤ 81 := by decide +kernel
  have b1 : (inner a b : ℝ) ≤ 81 := by exact_mod_cast bounded a b
  have b2 : (inner c d : ℝ) ≤ 81 := by exact_mod_cast bounded c d
  obtain pos|neg := sq_eq_sq_iff_eq_or_eq_neg.mp h
  · exact_mod_cast (show (inner a b : ℝ) = inner c d by linarith)
  · linarith

theorem degree_perm (s : Equiv.Perm (Fin 30)) (h : ∀ a b, inner (s a) (s b)=inner a b) (a : Fin 30) :
    degree (s a) = degree a := by
  rw [degree_exact,degree_exact]
  let e : {b : Fin 30 // inner a b = 0} ≃ {b : Fin 30 // inner (s a) b = 0} :=
    { toFun := fun b => ⟨s b.val,(h a b.val).trans b.property⟩
      invFun := fun b => ⟨s.symm b.val,by rw [← h, s.apply_symm_apply]; exact b.property⟩
      left_inv := fun _ => Subtype.ext (s.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (s.apply_symm_apply _) }
  exact (Fintype.card_congr e).symm

/-- An arbitrary ambient motion carrying all root edge sites by a permutation
and respecting the three ordered sites preserves the marked flag label. -/
theorem mark_of_motion (g : Motion) (s : Equiv.Perm (Fin 30))
    (hg : ∀ a, g.toEquiv (neighbor a) = neighbor (s a))
    {a b : RootFlag} (h : ∀ j, s (rayOf a j)=rayOf b j) : mark a = mark b := by
  have gi (u v) : inner (s u) (s v)=inner u v := inner_of_distance (by rw [← hg,← hg,g.metric])
  have dg (j) : degree (rayOf b j)=degree (rayOf a j) := by rw [← h,degree_perm _ gi]
  have gram (i j) : gramPair b i j = gramPair a i j := by
    change inner (rayOf b i) (rayOf b j) = inner (rayOf a i) (rayOf a j)
    rw [← h i,← h j,gi]
  apply sig_injective
  rw [← sig_exact,← sig_exact]
  simp only [sig,metricTag,gram,dg]

#print axioms mark_of_motion
end Census.FourCapPrimal
