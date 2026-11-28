import UniversalCellTarget
import RegisterGaugeFaces

/-! Every positive-rank state component is connected. A smaller state is
reached by one of four fixed words, exhausting all literal supplied
tables. Rank zero is absent, so this descent lifts to paths fixing the
actual geometric rank-zero corner. -/
namespace Census.UniversalSite
open RegisterGauge EndpointRegister EndpointContinuation FlagDevelopment.Models Geometry Set UniversalCell
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private def candidates : List (List (Fin 4)) := [[1],[2],[3],[2,3,2,3,2]]
private def raw (p : Problem) (r : Fin 4) (i : Nat) : Nat :=
  slot (if r=1 then p.s₁ else if r=2 then p.s₂ else p.s₃) i
private def descent (p : Problem) := (List.range p.n).all fun i =>
  i==0 || candidates.any fun w => decide (run (raw p) i w < i)
private theorem tables : suppliedTables.all descent = true := by decide +kernel
private theorem positive : candidates.all (fun w => decide ((0 : Fin 4) ∉ w))=true := by decide +kernel

variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)

private theorem actual (i : Fin p.n) (w : List (Fin 4)) (free : 0∉w) :
    (run a.rank i w).val=run (raw p) i.val w := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih =>
    have nr : r≠0 := fun eq => free (eq ▸ List.mem_cons_self)
    have step : (a.rank r i).val = raw p r i.val := by
      fin_cases r <;> first | rfl | exact False.elim (nr rfl)
    change (run a.rank (a.rank r i) w).val=run (raw p) (raw p r i.val) w
    rw [ih _ (fun h => free (List.mem_cons_of_mem _ h)),step]

include hp in
private theorem to_zero (i : Fin p.n) : ∃ w, (0 : Fin 4)∉w ∧ (run a.rank i w).val=0 := by
  have descend (j : Nat) : ∀ x : Fin p.n, x.val=j → ∃ w, (0 : Fin 4)∉w ∧ (run a.rank x w).val=0 := by
    induction j using Nat.strong_induction_on with | h j ih =>
      intro x value
      by_cases z : x.val=0
      · exact ⟨[],by simp,z⟩
      · have h := List.all_eq_true.mp (List.all_eq_true.mp tables p hp) x.val (List.mem_range.mpr x.isLt)
        simp only [beq_eq_false_iff_ne.mpr z,Bool.false_or] at h
        obtain ⟨w,mem,lower⟩ := List.any_eq_true.mp h
        have free := of_decide_eq_true (List.all_eq_true.mp positive w mem)
        have less : (run a.rank x w).val<j := (actual a x w free) ▸ value ▸ (of_decide_eq_true lower)
        obtain ⟨v,hv,at0⟩ := ih _ less (run a.rank x w) rfl
        exact ⟨w++v,fun h => (List.mem_append.mp h).elim free hv,by rw [append]; exact at0⟩
  exact descend i.val i rfl

include hp in
theorem connected (x y : Fin p.n) : ∃ w, (0 : Fin 4)∉w ∧ run a.rank x w=y := by
  obtain ⟨v,nv,hv⟩ := to_zero hp a x
  obtain ⟨w,nw,hw⟩ := to_zero hp a y
  have same : run a.rank x v=run a.rank y w := Fin.ext (hv.trans hw.symm)
  exact ⟨v++w.reverse,fun h => (List.mem_append.mp h).elim nv (fun z => nw (List.mem_reverse.mp z)),by
    rw [append,same,back a.rank a.rank_back]⟩

variable {q : Fin p.n}
private theorem finish_state (u : (system hp a).Lift q) (w : List (Fin 4)) :
    (finish u w).val.1=run a.rank u.val.1 w := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih => exact ih _

def flags (hp : p∈suppliedTables) (a : Accepted p e) (q : Fin p.n) : Family :=
  Set.range ((models hp a).body (q:=q))

theorem return_maps (g : (system hp a).returns q) :
    maps ((models hp a).motion g.val) (flags hp a q) (flags hp a q) := by
  intro C
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,(models hp a).moveBody g i⟩
  · rintro ⟨i,hit⟩
    obtain ⟨j,rfl⟩ := ((system hp a).reindex q g).surjective i
    exact ⟨j,Set.image_injective.mpr ((models hp a).act g.val).injective (((models hp a).moveBody g j).symm.trans hit)⟩

theorem move_corner (g : (system hp a).returns q) (i : (system hp a).Lift q) (r : Fin 4) :
    (ranked hp a).corner ((system hp a).reindex q g i) r =
    ((models hp a).motion g.val).toEquiv ((ranked hp a).corner i r) := by
  change (models hp a).act (g.val*i.val.2) _ = (models hp a).act g.val ((models hp a).act i.val.2 _)
  rw [map_mul]
  rfl

/-- The witness belongs to the actual based return subgroup. Its ambient
motion carries the whole family of flag tetrahedra setwise and sends
one prescribed rank-zero corner to the other. -/
theorem transitive (i j : (system hp a).Lift q) : ∃ g : (system hp a).returns q,
    maps ((models hp a).motion g.val) (flags hp a q) (flags hp a q) ∧
    ((models hp a).motion g.val).toEquiv ((ranked hp a).corner i 0) = (ranked hp a).corner j 0 := by
  obtain ⟨w,free,same⟩ := connected hp a i.val.1 j.val.1
  obtain ⟨g,idx⟩ := ((system hp a).same_state_iff q (finish i w) j).mp ((finish_state hp a i w).trans same)
  have fixed := (ranked hp a).held_corner i w 0 free
  exact ⟨g,return_maps hp a g,by rw [← fixed,← move_corner hp a g,idx]⟩

#print axioms connected
#print axioms transitive
end Census.UniversalSite
