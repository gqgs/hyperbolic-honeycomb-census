import trivial_search_forest

/-! Local, deterministic binding of forest facts to absolute signed-clause masks.
Subtree checks can be distributed across pages of the raw clause dictionary. -/
namespace Census.TrivialForest
open BitRup.Sparse

def factMatch (bitsAt : Nat → Nat) (limit : Nat) (f : Fact) : Bool :=
  decide (f.id < limit) && (bitsAt f.id == bits f.row)

def leafMatch {p K} (s : Schema p K) (data : Data) (node : Nat) (D : List Nat)
    (bitsAt : Nat → Nat) (limit : Nat) : Bool :=
  (List.finRange K).all (fun j =>
    let i:=pick s data node j
    D.contains i || factMatch bitsAt limit (fact (data node j.val) D i true))

theorem leafMatch_sound {p K} (s : Schema p K) (data : Data) (node : Nat) (D : List Nat)
    {bitsAt limit} (ok : leafMatch s data node D bitsAt limit=true) (f : Fact)
    (use : used s data D (.leaf node) f) : factMatch bitsAt limit f=true := by
  obtain ⟨j,away,rfl⟩ := use
  have h := List.all_eq_true.mp ok j (show j ∈ List.finRange K from List.mem_ofFn.mpr ⟨j,rfl⟩)
  simpa [away] using h

mutual
def shapeMatch {p K n} (s : Schema p K) (data : Data) (bitsAt : Nat → Nat)
    (limit : Nat) (D : List Nat) : Shape K n → Bool
  | .leaf node => leafMatch s data node D bitsAt limit
  | .split node rk kids => arcMatch s data bitsAt limit node (s.row rk) D (s.row rk) kids
def arcMatch {p K n} (s : Schema p K) (data : Data) (bitsAt : Nat → Nat)
    (limit node : Nat) (orig D r : List Nat) : Arcs K n → Bool
  | .nil => r.all (fun i => factMatch bitsAt limit (negFact data node orig D i))
  | .next k child tail =>
      (r.take k).all (fun i => factMatch bitsAt limit (negFact data node orig D i)) &&
      match r.drop k with
      | [] => true
      | i::rs => shapeMatch s data bitsAt limit (i::D) child &&
        arcMatch s data bitsAt limit node orig D rs tail
end

mutual
theorem shapeMatch_sound {p K n} (s : Schema p K) (data : Data) (bitsAt : Nat → Nat)
    (limit : Nat) (D : List Nat) (t : Shape K n) :
    shapeMatch s data bitsAt limit D t = true → ∀ f, used s data D t f → factMatch bitsAt limit f=true :=
  match t with
  | .leaf node => fun ok => leafMatch_sound s data node D ok
  | .split node rk kids => fun ok =>
    arcMatch_sound s data bitsAt limit node (s.row rk) D (s.row rk) kids ok
termination_by structural t
theorem arcMatch_sound {p K n} (s : Schema p K) (data : Data) (bitsAt : Nat → Nat)
    (limit node : Nat) (orig D r : List Nat) (t : Arcs K n) :
    arcMatch s data bitsAt limit node orig D r t=true →
    ∀ f, arcUsed s data node orig D r t f → factMatch bitsAt limit f=true :=
  match t with
  | .nil => fun ok f use => by
      obtain ⟨i,hi,rfl⟩ := use
      exact List.all_eq_true.mp ok i hi
  | .next k child tail => fun ok f use => by
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      rcases use with ⟨i,hi,rfl⟩ | selected
      · exact List.all_eq_true.mp left i hi
      · cases e : r.drop k with
        | nil => simp [e] at selected
        | cons i rs =>
          rw [e] at selected right
          rcases selected with yes | no
          · exact shapeMatch_sound s data bitsAt limit (i::D) child (Bool.and_eq_true_iff.mp right).1 f yes
          · exact arcMatch_sound s data bitsAt limit node orig D rs tail (Bool.and_eq_true_iff.mp right).2 f no
termination_by structural t
end

theorem valid_of_match {p : Problem} {raw : Nat → List Nat} {limit : Nat}
    (univ : TrivialUpperTree.Universal p raw limit) {bitsAt : Nat → Nat}
    (eq : ∀j, bitsAt j = bits (raw j)) {f : Fact} (matchOK : factMatch bitsAt limit f=true) :
    f.Valid p := by
  obtain ⟨bound,same⟩ := Bool.and_eq_true_iff.mp matchOK
  have val := beq_iff_eq.mp same
  rw [eq] at val
  intro ids sol
  apply (sat_bits _ _).mp
  rw [←val]
  exact (sat_bits _ _).mpr (univ ids sol f.id (of_decide_eq_true bound))

theorem upper_of_checked_dictionary {p K n} (good : TrivialMask.Good p) (s : Schema p K)
    (d : Data) (D : List Nat) (t : Shape K n) {raw : Nat → List Nat} {limit : Nat}
    (univ : TrivialUpperTree.Universal p raw limit) {bitsAt : Nat → Nat}
    (eq : ∀j, bitsAt j = bits (raw j)) (check : shapeMatch s d bitsAt limit D t=true) :
    TrivialMask.count p (TrivialMask.mask D) ≤ n :=
  tree_bound good s d D t (fun f use => valid_of_match univ eq (shapeMatch_sound s d bitsAt limit D t check f use))

#print axioms upper_of_checked_dictionary
end Census.TrivialForest
