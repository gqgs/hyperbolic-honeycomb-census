import trivial_search_global_cut

namespace Census.TrivialForest.SparseCut
open GlobalCut TrivialMask TrivialRectangle

/-- A graft's size is its external quantitative promise. The tree stored in it
is ignored by the local split and its certificate. -/
def token {K : Nat} (rk : Fin K) : (n : Nat) → Shape K n
  | 0 => .split 0 rk .nil
  | n+1 => .split 0 rk (.next (a:=n) (b:=1) 0 (token rk n) (.next 0 (.leaf 0) .nil))

mutual
def promises {p K n} (s : Schema p K) (D : List Nat) : Region K n → List Prop
  | @Region.graft _ m _ => [count p (mask D) ≤ m]
  | .leaf _ => []
  | .split _ rk rs => armPromises s D (s.row rk) rs
def armPromises {p K n} (s : Schema p K) (D r : List Nat) : Arms K n → List Prop
  | .nil => []
  | .next k t tail =>
    match r.drop k with
    | [] => []
    | i::rs => promises s (i::D) t ++ armPromises s D rs tail
end

private theorem append_holds (a b : List Prop) : Holds (a++b) ↔ Holds a ∧ Holds b := by
  induction a with
  | nil => simp [Holds]
  | cons p ps ih => simp [Holds,ih,and_assoc]

private theorem negative {p : Problem} {D : List Nat} {i w : Nat}
    (v : (fact w D i false).Valid p) : count p (2^i ||| mask D)=0 := by
  apply zero_of
  intro ids hs
  have sub : i::D ⊆ ids := fun j hj => by
    simpa using (below_iff _ _).mp (show below (mask (i::D)) (mask ids)=true from hs.2) j (by simpa using hj)
  have off := Fact.conclusion v hs.1 (fun _ h => sub (List.mem_cons_of_mem _ ((selected_subset _ _) h)))
  have on : (mask ids).testBit i=true := by simpa using sub (by simp : i∈i::D)
  change (mask ids).testBit i=false at off
  simp_all

private theorem sum_zero {p : Problem} {m : Nat} {r : List Nat}
    (h : ∀i∈r, count p (2^i ||| m)=0) : upperSum p m r=0 := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    change count p (2^i ||| m)+upperSum p m r=0
    rw [h i (by simp),ih fun j hj=>h j (by simp [hj])]

/- A signed-clause bank bounds a cut once every external child count is known.
In particular an earlier symmetry-related branch can discharge a promise with
a different chart order and a different tree. -/
mutual
theorem bound {p K n} (g : Good p) (s : Schema p K) (d : Data) (raw : Nat → Nat)
    (lim : Nat) (V : ∀f, factMatch raw lim f=true → f.Valid p) (D : List Nat) (cut : Region K n) :
    check s d raw lim D cut=true → Holds (promises s D cut) → count p (mask D) ≤ n :=
  match cut with
  | .graft _ => fun _ h=>h.1
  | .leaf id => fun eq _ => tree_bound g s d D (.leaf id) fun f hf =>
      V f (leafMatch_sound s d id D eq f hf)
  | .split id rk rs => fun eq P => Nat.le_trans (Nat.le_of_eq (split_count p g _ _ (s.real rk)))
      (boundArms g s d raw lim V id (s.row rk) D (s.row rk) rs eq P)
termination_by structural cut
theorem boundArms {p K n} (g : Good p) (s : Schema p K) (d : Data) (raw : Nat → Nat)
    (lim : Nat) (V : ∀f, factMatch raw lim f=true → f.Valid p) (id : Nat) (orig D r : List Nat) (cut : Arms K n) :
    checkArms s d raw lim id orig D r cut=true → Holds (armPromises s D r cut) →
      upperSum p (mask D) r ≤ n :=
  match cut with
  | .nil => fun h _ => Nat.le_of_eq (sum_zero (fun i hi => negative (V _ (List.all_eq_true.mp h i hi))))
  | @Arms.next _ a b k t tail => fun eq Ps => by
    obtain ⟨lh,rh⟩ := Bool.and_eq_true_iff.mp eq
    have zero : upperSum p (mask D) (r.take k)=0 := sum_zero fun i hi =>
      negative (V _ (List.all_eq_true.mp lh i hi))
    have drop : upperSum p (mask D) r=upperSum p (mask D) (r.drop k) := by
      calc
        _ = upperSum p (mask D) (r.take k++r.drop k) := congrArg _ (List.take_append_drop k r).symm
        _ = _ := by simp only [upperSum,List.map_append,List.sum_append_nat] at zero ⊢; omega
    rw [drop]
    cases E : r.drop k with
    | nil => exact Nat.zero_le _
    | cons i rs =>
      rw [E] at rh
      have P := (append_holds _ _).mp (show Holds (promises s (i::D) t ++ armPromises s D rs tail) from by
        simpa [armPromises,E] using Ps)
      apply addUpper (a:=a) (b:=b)
      · exact bound g s d raw lim V (i::D) t (Bool.and_eq_true_iff.mp rh).1 P.1
      · exact boundArms g s d raw lim V id orig D rs tail (Bool.and_eq_true_iff.mp rh).2 P.2
termination_by structural cut
end

#print axioms bound
end Census.TrivialForest.SparseCut
