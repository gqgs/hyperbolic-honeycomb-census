import RegisterGaugeFrames
import RegisterGaugeWordData

/-! Nonconsecutive squares and polygon relations on complete Klein frames.
The finite tests compare homogeneous integer matrices in seven common
metric gauges. The statements apply to every passing supplied endpoint. -/
namespace Census.RegisterGauge
open Geometry Projective EndpointRegister ResidueFan
set_option maxRecDepth 80000
set_option maxHeartbeats 0

private theorem iso_lifts (i : Fin 32) : Lifts (matrixAt i) (isometry i).val :=
  lifts_act (sim i) (fun _ => rfl)

private theorem product_lifts {M N : M4} {g h : OneCap.Frame}
    (hg : Lifts M g.val) (hh : Lifts N h.val) : Lifts (prod M N) (g*h).val :=
  lifts_comp (d:=1) (by decide) (fun _ _ => (one_mul _).symm) hg hh

private theorem scaled_lifts {M : M4} {g : Equiv.Perm Point} (h : Lifts M g)
    {c : Int} (pos : 0 < c) : Lifts (fun i j => c * M i j) g := by
  intro x
  obtain ⟨d,hd,row⟩ := h x
  refine ⟨(c:ℝ)*d,mul_pos (by exact_mod_cast pos) hd,?_⟩
  intro i
  calc
    mv (fun i j => c*M i j) (hom x.val) i = (c:ℝ)*mv M (hom x.val) i := by
      simp [mv,Finset.mul_sum,mul_assoc]
    _ = _ := by rw [row i,mul_assoc]

private def proportional (A B : M4) : Prop :=
  0 < A 3 3 ∧ 0 < B 3 3 ∧ ∀ i j, B 3 3*A i j = A 3 3*B i j
private instance (A B : M4) : Decidable (proportional A B) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ _ _, _))

private theorem same_frame {A B : M4} {g h : OneCap.Frame}
    (p : proportional A B) (hg : Lifts A g.val) (hh : Lifts B h.val) : g = h := by
  obtain ⟨posA,posB,eq⟩ := p
  have e : (fun i j => B 3 3*A i j) = (fun i j => A 3 3*B i j) := funext fun i => funext (eq i)
  have l := scaled_lifts hg posB
  rw [e] at l
  exact Subtype.ext (lifts_unique l (scaled_lifts hh posA))

def firstRank (i : Fin 3) : Fin 4 := if i=2 then 1 else 0
def secondRank (i : Fin 3) : Fin 4 := if i=0 then 2 else 3
private def pairMatrix (s : Fin 7) (r : Fin 4) (u : Fin 7) (k : Fin 4) (t : Fin 7) : M4 :=
  prod (matrixAt (index s r u)) (matrixAt (index u k t))

private theorem squareCode (i : Fin 3) (s : Fin 7) :
    ∀ u v t : Fin 7, legal s (firstRank i) u → legal u (secondRank i) t →
      legal s (secondRank i) v → legal v (firstRank i) t →
      proportional (pairMatrix s (firstRank i) u (secondRank i) t)
        (pairMatrix s (secondRank i) v (firstRank i) t) := by
  fin_cases i <;> fin_cases s <;> decide +kernel

variable {p : Problem} {e : Nat}

/-- Complete right-frame steps commute for ranks 02, 03, and 13, even
when the state table has loops or identifications. -/
theorem square_steps (hp : p ∈ suppliedTables) (a : Accepted p e) (i : Fin 3) :
    Function.Commute ((system hp a).step (firstRank i)) ((system hp a).step (secondRank i)) := by
  let r := firstRank i
  let k := secondRank i
  have square : Function.Commute (a.rank r) (a.rank k) := by
    fin_cases i
    · exact a.commute02
    · exact a.commute03
    · exact a.commute13
  rintro ⟨q,f⟩
  apply Prod.ext
  · exact square q
  · let u := a.rank r q
    let v := a.rank k q
    let t := a.rank k u
    have last : a.rank r v = t := square q
    have back : legal (stateType v) r (stateType t) := last ▸ allowed hp a r v
    have cert := squareCode i (stateType q) (stateType u) (stateType v) (stateType t)
      (allowed hp a r q) (allowed hp a k u) (allowed hp a k q) back
    have pair := same_frame cert (product_lifts (iso_lifts _) (iso_lifts _))
      (product_lifts (iso_lifts _) (iso_lifts _))
    change (f * isometry (index _ k (stateType v))) * isometry (index _ r (stateType (a.rank r v))) =
      (f * isometry (index _ r (stateType u))) * isometry (index _ k (stateType t))
    rw [last,mul_assoc,mul_assoc]
    exact congrArg (f * ·) pair.symm

private theorem oneUnique : ∀ s t : Fin 7, legal s 1 t → t = nextOne s := by decide +kernel
private def turnMatrix (s : Fin 7) : M4 := pairMatrix s 0 s 1 (nextOne s)
private noncomputable def turnFrame (s : Fin 7) : OneCap.Frame :=
  isometry (index s 0 s) * isometry (index s 1 (nextOne s))

/-- Product of n successive rank-0/rank-1 turns, in the common frame. -/
private noncomputable def turns : Nat → Fin 7 → OneCap.Frame
  | 0,_ => 1
  | n+1,s => turnFrame s * turns n (nextOne s)

private theorem initial (s : Fin 7) : ∀ i j, prefixMatrix 0 s i j = if i=j then 1 else 0 := by
  fin_cases s <;> decide +kernel
private theorem stepEntries (n : Fin 6) (s : Fin 7) : ∀ i j,
    prod (turnMatrix s) (prefixMatrix n.castSucc (nextOne s)) i j = prefixMatrix n.succ s i j := by
  fin_cases n <;> fin_cases s <;> decide +kernel

private theorem turns_lift (n : Nat) (hn : n<7) (s : Fin 7) :
    Lifts (prefixMatrix ⟨n,hn⟩ s) (turns n s).val := by
  induction n generalizing s with
  | zero => exact lifts_id (d:=1) (by decide) (initial s)
  | succ n ih =>
    let m : Fin 6 := ⟨n,by omega⟩
    exact lifts_comp (d:=1) (by decide) (fun i j => (stepEntries m s i j).trans (one_mul _).symm)
      (product_lifts (iso_lifts _) (iso_lifts _)) (ih (by omega) (nextOne s))

private theorem orderBound (s : Fin 7) : orderOf s < 7 := by fin_cases s <;> decide +kernel
private theorem lastEntries (s : Fin 7) :
    let M := prefixMatrix ⟨orderOf s,orderBound s⟩ s
    0 < M 3 3 ∧ ∀ i j, M i j = if i=j then M 3 3 else 0 := by
  fin_cases s <;> decide +kernel

private theorem polygonFrame (s : Fin 7) : turns (orderOf s) s = 1 :=
  Subtype.ext (lifts_unique (turns_lift _ (orderBound s) _) (lifts_id (lastEntries s).1 (lastEntries s).2))

noncomputable def faceTurn (hp : p ∈ suppliedTables) (a : Accepted p e) :=
  (system hp a).step 1 ∘ (system hp a).step 0

private theorem turn_type (hp : p ∈ suppliedTables) (a : Accepted p e) (x : Fin p.n) :
    stateType (a.rank 0 x) = stateType x ∧ stateType (a.faceStep x) = nextOne (stateType x) := by
  have z : stateType (a.rank 0 x) = stateType x := congrArg (Fin.ofNat 7) (a.preserves_tag x).symm
  exact ⟨z,(oneUnique _ _ (allowed hp a 1 (a.rank 0 x))).trans (congrArg nextOne z)⟩

private theorem iterate_turn (hp : p ∈ suppliedTables) (a : Accepted p e) (n : Nat)
    (x : Fin p.n) (f : OneCap.Frame) :
    (faceTurn hp a)^[n] (x,f) = (a.faceStep^[n] x, f * turns n (stateType x)) := by
  induction n generalizing x f with
  | zero => simp [turns]
  | succ n ih =>
    have type := turn_type hp a x
    have step : faceTurn hp a (x,f) = (a.faceStep x, f * turnFrame (stateType x)) := by
      refine Prod.ext ?_ ?_
      · rfl
      · change (f * isometry (index _ 0 (stateType (a.rank 0 x)))) *
          isometry (index (stateType (a.rank 0 x)) 1 (stateType (a.faceStep x))) = _
        rw [type.1,type.2,mul_assoc]
        rfl
    rw [Function.iterate_succ_apply,step,ih,Function.iterate_succ_apply,type.2]
    simp [turns,mul_assoc]

/-- The exact recorded polygon order closes both the label state and the
whole isometry. No freeness assumption on the unframed endpoint is used. -/
theorem polygon_steps (hp : p ∈ suppliedTables) (a : Accepted p e) (x : Fin p.n) (f : OneCap.Frame) :
    (faceTurn hp a)^[slot p.orders x.val] (x,f) = (x,f) := by
  rw [iterate_turn,a.polygon_return,←order_exact hp x,polygonFrame,mul_one]

private theorem earlierEntries (s n : Fin 7) : 0 < n.val → n.val < orderOf s →
    prefixMatrix n s 0 3 ≠ 0 ∨ prefixMatrix n s 1 3 ≠ 0 ∨ prefixMatrix n s 2 3 ≠ 0 := by
  fin_cases s <;> fin_cases n <;> decide +kernel

private theorem nonidentity {M : M4} {g : OneCap.Frame} (h : Lifts M g.val)
    (col : M 0 3 ≠ 0 ∨ M 1 3 ≠ 0 ∨ M 2 3 ≠ 0) : g ≠ 1 := by
  rintro rfl
  obtain ⟨d,_,row⟩ := h origin
  have x := row 0
  have y := row 1
  have z := row 2
  simp [mv,hom,origin,four,Fin.sum_univ_four] at x y z
  rcases col with h | h | h
  · exact h (by exact_mod_cast x)
  · exact h (by exact_mod_cast y)
  · exact h (by exact_mod_cast z)

/-- The polygon order is the least positive period of a complete framed
flag under the rank-0/rank-1 turn. -/
theorem polygon_no_early_step (hp : p ∈ suppliedTables) (a : Accepted p e) (x : Fin p.n)
    (f : OneCap.Frame) (n : Nat) (pos : 0<n) (lt : n<slot p.orders x.val) :
    (faceTurn hp a)^[n] (x,f) ≠ (x,f) := by
  rw [←order_exact hp x] at lt
  have bound := lt_trans lt (orderBound _)
  have bad := nonidentity (turns_lift n bound (stateType x)) (earlierEntries _ ⟨n,bound⟩ pos lt)
  rw [iterate_turn]
  intro eq
  have frame : f * turns n (stateType x) = f := congrArg Prod.snd eq
  exact bad (mul_left_cancel (a:=f) (frame.trans (mul_one f).symm))

#print axioms polygon_no_early_step
#print axioms square_steps
#print axioms polygon_steps
end Census.RegisterGauge
