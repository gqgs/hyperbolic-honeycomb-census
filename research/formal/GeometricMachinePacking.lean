import GeometricOrbitMachine

/-! Serialize the intrinsic orbit permutations into the endpoint
checker's nine-bit layout. The final four Problem fields belong to the
separate selector/orientation presentation and can be supplied freely:
the endpoint validator reads none of them. -/
namespace Census.Geometry.Recovery.Machine
open Set EndpointRegister

private def digits : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => f 0+512*digits n (fun i => f (i+1))

private theorem next_slot (a b i : Nat) (small : a<512) : slot (a+512*b) (i+1)=slot b i := by
  simp only [slot,Nat.shiftRight_eq_div_pow,show 9*(i+1)=9+9*i by omega,pow_add,←Nat.div_div_eq_div_mul]
  have q : (a+512*b)/512=b := by omega
  change (a+512*b)/512/(2^(9*i))%512 = _
  rw [q]

private theorem read_digits (n : Nat) (f : Nat → Nat) (small : ∀ i<n, f i<512)
    (i : Nat) (hi : i<n) : slot (digits n f) i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      change (f 0+512*digits n (fun i => f (i+1))) >>> (9*0) % 512=f 0
      simp [Nat.add_mod,Nat.mod_eq_of_lt (small 0 (by omega))]
    | succ i =>
      rw [digits,next_slot _ _ _ (small 0 (by omega))]
      exact ih (fun t => f (t+1)) (fun j h => small (j+1) (by omega)) i (by omega)

private def pack {n : Nat} (f : Fin n → Nat) :=
  digits n (fun i => if h : i<n then f ⟨i,h⟩ else 0)
private theorem decode {n : Nat} (f : Fin n → Nat) (small : ∀ i, f i<512) (x : Fin n) :
    slot (pack f) x=f x := by
  rw [pack,read_digits n _ (fun i h => by simpa only [dif_pos h] using small ⟨i,h⟩) x x.isLt,dif_pos x.isLt]

noncomputable abbrev size (X : Tiling) := Nat.card (State X)
noncomputable def named (X : Tiling) (r : Fin 4) (x : Fin (size X)) :=
  numbering X (rank X r ((numbering X).symm x))
noncomputable def namedType (X : Tiling) (x : Fin (size X)) := typeAt ((numbering X).symm x)
noncomputable def wordAt (X : Tiling) (r : Fin 4) := pack fun x => (named X r x).val

private theorem bounded (X : Tiling) : size X < 512 :=
  lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0<336) (state_card X).2) (by decide)
theorem read_word (X : Tiling) (r : Fin 4) (x : Fin (size X)) : slot (wordAt X r) x=(named X r x).val :=
  decode _ (fun j => (named X r j).isLt.trans (bounded X)) x

/-- Fill the fields used by the endpoint validator. The remaining
independent selector and parity data are retained from the parameter. -/
noncomputable def recovered (X : Tiling) (other : Problem) : Problem :=
  {other with
    n := size X
    s₁ := wordAt X 1
    s₂ := wordAt X 2
    s₃ := wordAt X 3
    tags := pack (fun x => (namedType X x).val)
    orders := pack (fun x => RegisterGauge.orderOf (namedType X x))}

theorem read_tag (X : Tiling) (other : Problem) (x : Fin (size X)) :
    slot (recovered X other).tags x=(namedType X x).val := decode _ (fun j => (namedType X j).isLt.trans (by decide)) x

theorem read_order (X : Tiling) (other : Problem) (x : Fin (size X)) :
    slot (recovered X other).orders x=RegisterGauge.orderOf (namedType X x) := by
  have ck : ∀ t : Fin 7, RegisterGauge.orderOf t<512 := by decide
  exact decode _ (fun j => ck (namedType X j)) x

private theorem named_back (X : Tiling) (r : Fin 4) (x : Fin (size X)) : named X r (named X r x)=x := by
  simp only [named,Equiv.symm_apply_apply]
  rw [involutive X r,Equiv.apply_symm_apply]

private theorem named_comm (X : Tiling) (i j : Fin 4) (far : i.val+1<j.val) (x : Fin (size X)) :
    named X i (named X j x)=named X j (named X i x) := by
  simp only [named,Equiv.symm_apply_apply]
  exact congrArg _ (commute X i j far _)

private theorem named_type (X : Tiling) (x : Fin (size X)) : namedType X (named X 0 x)=namedType X x := by
  simp only [namedType,named,Equiv.symm_apply_apply]
  induction (numbering X).symm x using Quotient.inductionOn with
  | _ f => exact zero_type f

private theorem read_walk (X : Tiling) (o : Problem) (n : Nat) (x : Fin (size X)) :
    Census.walk (recovered X o) (wordAt X 0) n x =
      (numbering X ((fun q => rank X 1 (rank X 0 q))^[n] ((numbering X).symm x))).val := by
  induction n generalizing x with
  | zero => simp [Census.walk]
  | succ n ih =>
    rw [Census.walk]
    change Census.walk _ _ n (slot (wordAt X 1) (slot (wordAt X 0) x))=_
    rw [read_word,read_word,ih,Function.iterate_succ_apply]
    simp only [named,Equiv.symm_apply_apply]

private theorem word_ok (X : Tiling) (o : Problem) (r : Fin 4) : wordOK (recovered X o) (wordAt X r)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  let x : Fin (size X) := ⟨i,List.mem_range.mp hi⟩
  change (decide (slot (wordAt X r) x < size X) && (slot (wordAt X r) (slot (wordAt X r) x) == x.val))=true
  rw [read_word,read_word,named_back]; simp [(named X r x).isLt]

theorem packed_accepted (X : Tiling) (o : Problem) : Accepted (recovered X o) (wordAt X 0) := by
  constructor
  · have square : (List.range (size X)).all (fun i => slot (wordAt X 1) (slot (wordAt X 3) i) == slot (wordAt X 3) (slot (wordAt X 1) i)) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      let x : Fin (size X) := ⟨i,List.mem_range.mp hi⟩
      change (slot (wordAt X 1) (slot (wordAt X 3) x) == slot (wordAt X 3) (slot (wordAt X 1) x))=true
      simp only [read_word,beq_iff_eq]; exact congrArg Fin.val (named_comm X 1 3 (by decide) x)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨word_ok X o 1,word_ok X o 2⟩,word_ok X o 3⟩,square⟩
  · apply List.all_eq_true.mpr
    intro i hi
    let x : Fin (size X) := ⟨i,List.mem_range.mp hi⟩
    change (decide (slot (wordAt X 0) x<size X) && (slot (wordAt X 0) (slot (wordAt X 0) x)==x.val) &&
      (slot (recovered X o).tags x == slot (recovered X o).tags (slot (wordAt X 0) x)) &&
      (slot (wordAt X 0) (slot (wordAt X 2) x) == slot (wordAt X 2) (slot (wordAt X 0) x)) &&
      (slot (wordAt X 0) (slot (wordAt X 3) x) == slot (wordAt X 3) (slot (wordAt X 0) x)) &&
      (Census.walk (recovered X o) (wordAt X 0) (slot (recovered X o).orders x) x==x.val))=true
    simp only [read_word,read_tag,read_order,read_walk,named_back,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,namedType,period01,Equiv.apply_symm_apply]
    exact ⟨⟨⟨⟨⟨(named X 0 x).isLt,by trivial⟩,congrArg Fin.val (named_type X x).symm⟩,congrArg Fin.val (named_comm X 0 2 (by decide) x)⟩,
      congrArg Fin.val (named_comm X 0 3 (by decide) x)⟩,by trivial⟩

theorem rank_conjugacy (X : Tiling) (o : Problem) (r : Fin 4) (q : State X) :
    (packed_accepted X o).rank r (numbering X q)=numbering X (rank X r q) := by
  apply Fin.ext
  have read := read_word X r (numbering X q)
  simp only [named,Equiv.symm_apply_apply] at read
  fin_cases r <;> exact read

#print axioms rank_conjugacy
#print axioms packed_accepted
end Census.Geometry.Recovery.Machine
