import RegisterMarkMeaning
/-! Relators needed for the closed surface of one cell, on any accepted
endpoint of any supplied subgroup problem. The fixed (1,2) relator is
verified on the actual packed subgroup rows; (0,1) uses the endpoint's
variable polygon order, and (0,2) its certified commutation. -/
namespace Census.UniversalCell
open EndpointRegister RegisterGauge RegisterMarks
set_option maxRecDepth 80000
set_option maxHeartbeats 0

def run {S : Type*} (step : Fin 4 → S → S) (x : S) (w : List (Fin 4)) :=
  w.foldl (fun s r => step r s) x

theorem append {S : Type*} (f : Fin 4 → S → S) (x : S) (a b : List (Fin 4)) :
    run f x (a++b) = run f (run f x a) b := List.foldl_append

theorem back {S : Type*} (f : Fin 4 → S → S) (inv : ∀ r, Function.Involutive (f r))
    (w : List (Fin 4)) (x : S) : run f (run f x w) w.reverse=x := by
  induction w generalizing x with
  | nil => rfl
  | cons r w ih =>
    simp only [run,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rw [ih,inv]

def alternating (r s : Fin 4) : Nat → List (Fin 4)
  | 0 => []
  | n+1 => r :: s :: alternating r s n

theorem last_pair (r s : Fin 4) (n : Nat) :
    alternating r s n ++ [r,s] = alternating r s (n+1) := by
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg (fun w => r::s::w) ih

theorem alt_reverse (r s : Fin 4) (n : Nat) : (alternating r s n).reverse=alternating s r n := by
  induction n with
  | zero => rfl
  | succ i ih => simpa only [alternating,List.reverse_cons,List.append_assoc,ih] using last_pair s r i

def predict (s : Fin 7) (r : Fin 4) : Fin 7 :=
  if r=0 then s else if r=1 then (#[2,3,0,1,4,5,6] : Array (Fin 7))[s.val]!
  else (#[0,1,4,5,2,3,6] : Array (Fin 7))[s.val]!

theorem predicted {p : Problem} {e} (hp : p ∈ suppliedTables) (a : Accepted p e)
    (x : Fin p.n) (r : Fin 4) (ne : r≠3) : stateType (a.rank r x)=predict (stateType x) r := by
  have h : ∀ (s t : Fin 7) (r : Fin 4), r≠3 → legal s r t → t=predict s r := by decide +kernel
  exact h _ _ r ne (allowed hp a r x)

def per (tag : Fin 7) (r s : Fin 4) :=
  if r+s=1 ∧ (r=0 ∨ s=0) then orderOf tag
  else if r=0 ∨ s=0 then 2 else 3
private def fixedTurn (p : Problem) (x : Nat) := slot p.s₂ (slot p.s₁ x)
private def sixOK (p : Problem) := (List.range p.n).all fun x =>
  fixedTurn p (fixedTurn p (fixedTurn p x)) == x
private theorem six_all : suppliedTables.all sixOK=true := by decide +kernel

theorem closed {p : Problem} {e} (hp : p ∈ suppliedTables) (a : Accepted p e)
    (x : Fin p.n) (r s : Fin 4) (hr : r≠3) (hs : s≠3) (ne : r≠s) :
    run a.rank x (alternating r s (per (stateType x) r s))=x := by
  have c01 (n : Nat) (q : Fin p.n) : run a.rank q (alternating 0 1 n)=a.faceStep^[n] q := by
    induction n generalizing q with
    | zero => rfl
    | succ i ih => exact (ih (a.faceStep q)).trans (Function.iterate_succ_apply a.faceStep i q).symm
  have h01 : run a.rank x (alternating 0 1 (orderOf (stateType x)))=x := by
    rw [c01,order_exact hp]; exact a.polygon_return x
  have h02 : run a.rank x (alternating 0 2 2)=x := by
    change a.rank 2 (a.rank 0 (a.rank 2 (a.rank 0 x)))=x
    rw [a.commute02 (a.rank 0 x),a.rank_back,a.rank_back]
  have h12 : run a.rank x (alternating 1 2 3)=x := by
    apply Fin.ext
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp six_all p hp) x.val (List.mem_range.mpr x.isLt))
  have rev (r s : Fin 4) (m : Nat) (h : run a.rank x (alternating r s m)=x) :
      run a.rank x (alternating s r m)=x := by
    have b := back a.rank a.rank_back (alternating r s m) x
    rwa [h,alt_reverse] at b
  fin_cases r <;> fin_cases s <;> first
    | exact False.elim (ne rfl)
    | exact False.elim (hs rfl)
    | exact False.elim (hr rfl)
    | exact h01
    | exact h02
    | exact h12
    | exact rev 0 1 _ h01
    | exact rev 0 2 _ h02
    | exact rev 1 2 _ h12

#print axioms closed
end Census.UniversalCell
