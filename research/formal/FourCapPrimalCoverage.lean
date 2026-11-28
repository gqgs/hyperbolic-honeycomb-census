import FourCapPrimal
import FourCapPrimalWeights
import FourCapChamberCover

/-! Nonnegative exact homogeneous combinations place every flag tetrahedron
inside its assigned geometric residue hull. -/
namespace Census.FourCapPrimal
open Geometry Projective SiteSolids PrimalOrbit Set
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def weights (r : Fin 14) (j : Fin 4) := (flagWeights[r.val]!)[j.val]!
def scale (r : Fin 14) (j : Fin 4) := (flagScales[r.val]!)[j.val]!

def weightCheck (r : Fin 14) := (List.finRange 4).all fun j =>
  let row := rowKeys (baseFace (flagBase r))
  let w := weights r j
  w.all (fun a => row.contains a.1) && decide (0 < scale r j ∧
    ∀ k : Fin 4, (scale r j : Int) * flagQ r j k =
      (w.map fun a => (a.2 : Int) * alignedKey a.1 k).sum)

theorem weightCert (r : Fin 14) : weightCheck r = true := by fin_cases r <;> decide +kernel

theorem rowPoint {f : Fin 56} {k : Nat} (hk : k ∈ rowKeys f) :
    ∃ p ∈ seedSet f, Represents p (alignedKey k) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp (coords f)
  have keys : (faceTable5.row f).map Prod.fst = sites (setup5.kind f) := by simpa using first
  have hz : a.1 ∈ sites (setup5.kind f) := keys ▸ List.mem_map_of_mem ha
  have eq := of_decide_eq_true (List.all_eq_true.mp second a ha)
  let p := (motion physical f).toEquiv (placedSite _ a.1 hz)
  have rep : Represents p (faceTable5.key a.2) := represents_flat.mpr ⟨eq.1,key_coord hz eq⟩
  have h := invert_rep rep
  exact ⟨antipode.toEquiv p,(seedSet_iff _ _).mpr ⟨_,List.mem_map_of_mem ha,h⟩,h⟩

private theorem eval_list (l : R4) (w : List (Nat × Nat)) :
    linear l (fun k => ((w.map fun a => (a.2 : Int)*alignedKey a.1 k).sum : Int)) =
      (w.map fun a => (a.2 : ℝ) * linear l (fun k => (alignedKey a.1 k : ℝ))).sum := by
  induction w with
  | nil => simp [linear]
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    unfold linear at ih ⊢
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,ih,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _; ring

private theorem eval_scaled (l : R4) (x : Z4) (s : Nat) :
    linear l (fun k => ((s : Int) * x k : Int)) = (s : ℝ) * linear l (fun k => (x k : ℝ)) := by
  simp only [linear,Int.cast_mul,Int.cast_natCast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

private theorem affine_bary (l : R4) (v : Fin 4 → Z4) (w : Fin 4 → ℝ) :
    linear l (fun k => ∑ j, w j * (v j k : ℝ)) = ∑ j, w j * linear l (fun k => (v j k : ℝ)) := by
  simp only [linear,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _; ring

theorem flag_inside (r : Fin 14) {p : Point} (hp : inFlag r p) :
    p ∈ actualCell (baseFace (flagBase r)) := by
  rw [actual_hull]
  intro l bound
  obtain ⟨w,hw,he⟩ := hp
  have below (j : Fin 4) : linear l (fun k => (flagQ r j k : ℝ)) ≤ 0 := by
    obtain ⟨own,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (weightCert r) j (List.mem_finRange j))
    obtain ⟨pos,eq⟩ := of_decide_eq_true ok
    have nonpos (a : Nat × Nat) (ha : a ∈ weights r j) :
        (a.2 : ℝ) * linear l (fun k => (alignedKey a.1 k : ℝ)) ≤ 0 := by
      have hk : a.1 ∈ rowKeys (baseFace (flagBase r)) := by simpa using List.all_eq_true.mp own a ha
      obtain ⟨z,hz,rep⟩ := rowPoint hk
      have hz' := bound z hz
      have homEq := funext rep.2
      rw [homEq,linear_scale] at hz'
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by simpa using (div_le_iff₀ (by exact_mod_cast rep.1)).mp hz')
    have total (xs : List ℝ) (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
      induction xs with
      | nil => simp
      | cons x xs ih => exact add_nonpos (h x (by simp)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
    have sum : ((weights r j).map fun a => (a.2 : ℝ) *
        linear l (fun k => (alignedKey a.1 k : ℝ))).sum ≤ 0 :=
      total _ (fun x hx => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; exact nonpos a ha)
    rw [← eval_list] at sum
    have eq' : (fun k => ((scale r j : Int) * flagQ r j k : Int)) =
        (fun k => ((weights r j).map fun a => (a.2 : Int) * alignedKey a.1 k).sum) := funext eq
    have eqR := congrArg (fun u : Z4 => linear l (fun k => (u k : ℝ))) eq'
    change linear l (fun k => ((scale r j : Int) * flagQ r j k : Int)) = _ at eqR
    rw [eval_scaled] at eqR
    exact nonpos_of_mul_nonpos_right (eqR.trans_le sum) (by exact_mod_cast pos)
  rw [funext he,affine_bary]
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (below j)

theorem chamber_covered (p : Point) (hp : p ∈ FourCap.chamber) :
    ∃ b : Fin 5, p ∈ actualCell (baseFace b) := by
  obtain ⟨r,hr⟩ := FourCap.chamber_in_flags p hp
  exact ⟨_,flag_inside r hr⟩

#print axioms chamber_covered
#print axioms flag_inside
end Census.FourCapPrimal
