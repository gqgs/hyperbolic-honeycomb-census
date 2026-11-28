import ResidueFanTables

/-! The checked integer table controls actual permutations of the Klein ball.
In particular, every chamber-to-chamber return in a corner residue fixes the
point and is a word in the walls through that point. -/
namespace Census.FourCap.CornerTable
open Geometry Projective Set
open ResidueFan (Lifts)
set_option maxRecDepth 12000

noncomputable def wordMotion (c : Fin 8) : List (Fin 3) → Motion
  | [] => Motion.id
  | k::w => (wordMotion c w).then (mirror (cornerWalls c k))
noncomputable def repr (c : Fin 8) (a : Fin 24) : Equiv.Perm Point :=
  (wordMotion c (entry c a).word).toEquiv
noncomputable abbrev refl (i : Fin 6) := (mirror i).toEquiv
abbrev groupAt (p : Point) := ResidueFan.groupAt gap refl p

private theorem next_matrix (c a k) : ∀ i j,
    prod (mirrorMat (cornerWalls c k)) (entry c a).mat i j =
      9 * (entry c ((entry c a).next k)).mat i j :=
  of_decide_eq_true (transitions_ok c a) k

private theorem parent (c a) (h : (entry c a).word ≠ []) :
    let e := entry c a
    let b := entry c (e.next e.down)
    e.word = e.down :: b.word ∧ b.next e.down = a ∧
      ∀ j, (∑ t, row (cornerWalls c e.down) t * e.mat t j) =
        -(∑ t, (e.coeff t : Int) * row (cornerWalls c t) j) := by
  simpa [descent,h] using descent_ok c a

private theorem repr_empty (c a) (h : (entry c a).word = []) : repr c a = 1 := by
  rw [repr,h]; rfl

theorem lifts_repr (c a) : Lifts (entry c a).mat (repr c a) := by
  by_cases h : (entry c a).word = []
  · rw [repr_empty c a h]
    apply ResidueFan.lifts_id (by decide : (0:Int) < 9)
    simpa [descent,h] using descent_ok c a
  let e := entry c a
  let k := e.down
  let b := e.next k
  have info := parent c a h
  have expand : (entry c a).word = k :: (entry c b).word := info.1
  have back : (entry c b).next k = a := info.2.1
  have shorter : (entry c b).word.length < (entry c a).word.length := by rw [expand]; simp
  have mirrorLift := ResidueFan.lifts_act (mirrorSim (cornerWalls c k)) (mirror_apply _)
  have result := ResidueFan.lifts_comp (by decide : (0:Int) < 9)
    (next_matrix c b k) mirrorLift (lifts_repr c b)
  rw [back] at result
  change Lifts _ (wordMotion c _).toEquiv
  rw [expand]
  exact result
termination_by (entry c a).word.length

theorem repr_next (c a k) :
    repr c ((entry c a).next k) = refl (cornerWalls c k) * repr c a :=
  ResidueFan.lifts_unique (lifts_repr _ _)
    (ResidueFan.lifts_comp (by decide : (0:Int) < 9) (next_matrix c a k)
      (ResidueFan.lifts_act (mirrorSim _) (mirror_apply _)) (lifts_repr _ _))

private theorem wall_nonpos (c a) (h : (entry c a).word ≠ []) (y : Point)
    (hy : y ∈ chamber) : gap (cornerWalls c (entry c a).down) (repr c a y) ≤ 0 := by
  let e := entry c a
  let i := cornerWalls c e.down
  have cert := (parent c a h).2.2
  obtain ⟨s,hs,eq⟩ := lifts_repr c a y
  have pullback (j : Fin 4) : pull e.mat (fun k => (row i k : ℝ)) j =
      -(∑ k, (e.coeff k : ℝ) * (row (cornerWalls c k) j : ℝ)) := by
    simpa only [pull,Int.cast_neg,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun z : Int => (z : ℝ)) (cert j)
  have linearEq : linear (fun k => (row i k : ℝ)) (mv e.mat (hom y.val)) =
      s * gap i (repr c a y) := by
    unfold linear gap gapV; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [show mv e.mat (hom y.val) k = _ from eq k]; ring
  rw [linear_mv] at linearEq
  have nonpos : linear (pull e.mat (fun k => (row i k : ℝ))) (hom y.val) ≤ 0 := by
    change (∑ j, _ * _) ≤ 0
    simp_rw [pullback, neg_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    apply neg_nonpos.mpr
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (hy (cornerWalls c k)))
  exact nonpos_of_mul_nonpos_right (linearEq ▸ nonpos) hs

def Fits (p : Point) (c : Fin 8) := ∀ i, gap i p = 0 → i ∈ Set.range (cornerWalls c)

theorem bound {p c} (fit : Fits p c) : (groupAt p : Set (Equiv.Perm Point)) ⊆ Set.range (repr c) := by
  intro g hg
  have sub : groupAt p ≤ Subgroup.closure (Set.range (fun k => refl (cornerWalls c k))) := by
    apply (Subgroup.closure_le _).mpr
    rintro m ⟨i,hi,rfl⟩
    obtain ⟨k,rfl⟩ := fit i hi
    exact Subgroup.subset_closure ⟨k,rfl⟩
  exact ResidueFan.enumeratedClosure _ (repr c) ⟨0,repr_empty _ _ (start_ok c)⟩
    (fun k => mirror_involutive _) (fun k a => ⟨_,repr_next c a k⟩) (sub hg)

theorem finite_of_fits {p c} (fit : Fits p c) : (groupAt p : Set (Equiv.Perm Point)).Finite :=
  (Set.finite_range _).subset (bound fit)

theorem representative_of_fits {p c} (fit : Fits p c) {g : Equiv.Perm Point}
    (hg : g ∈ groupAt p) {y : Point} (hy : y ∈ chamber) (hz : g y ∈ chamber) :
    g y = y ∧ g ∈ groupAt y := by
  apply ResidueFan.wallDescent wallFix (repr c) (fun a => (entry c a).word.length)
      (fun _ h => bound fit h) _ hg hy hz
  intro a hn
  have ne : (entry c a).word ≠ [] := fun he => hn (repr_empty _ _ he)
  let e := entry c a
  refine ⟨cornerWalls c e.down,e.next e.down,?_,repr_next _ _ _,wall_nonpos c a ne⟩
  change (entry c (e.next e.down)).word.length < (entry c a).word.length
  rw [(parent _ _ ne).1]; exact Nat.lt_succ_self _

theorem cover_of_fits {p c} (hp : p ∈ chamber) (fit : Fits p c) :
    p ∈ interior (⋃ g : groupAt p, g.val '' chamber) := by
  apply ResidueFan.covers continuousGap wallFix hp (finite_of_fits fit) _ (energy p)
      (fun _ hi _ hz => energy_decreases hi hz)
  intro g hg; obtain ⟨a,rfl⟩ := bound fit hg
  exact (wordMotion c (entry c a).word).continuous

#print axioms finite_of_fits
#print axioms representative_of_fits
#print axioms cover_of_fits
end Census.FourCap.CornerTable
