import trivial_search_forest_align

/-! Separate bound on the absolute clause IDs inspected by a subtree. Its
signed-mask equality proof is reused unchanged from the full-root replay. -/
namespace Census.TrivialForest.IdRange
open BitRup.Sparse

mutual
def inside {K n} (cap : Nat) : Shape K n → Bool
  | .leaf i => decide (i<cap)
  | .split i _ t => decide (i<cap) && insideArcs cap t
def insideArcs {K n} (cap : Nat) : Arcs K n → Bool
  | .nil => true
  | .next _ t tail => inside cap t && insideArcs cap tail
end

mutual
theorem bound {p K n} (s : Schema p K) (d : Data) (cap limit : Nat)
    (width : ∀ j, (s.row j).length ≤ K) (W : ∀ j<cap, ∀ k<K, d j k/64%1048576-1<limit)
    (D : List Nat) (t : Shape K n) :
    inside cap t=true → ∀ f, used s d D t f → f.id<limit :=
  match t with
  | .leaf id => fun ok f h => by
    obtain ⟨j,_,rfl⟩ := h
    exact W id (of_decide_eq_true ok) j.val j.isLt
  | .split id rk kids => fun ok =>
    boundArcs s d cap limit width W id (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)
      (s.row rk) (width rk) D (s.row rk) (fun _ h => h) kids (Bool.and_eq_true_iff.mp ok).2
termination_by structural t
theorem boundArcs {p K n} (s : Schema p K) (d : Data) (cap limit : Nat)
    (width : ∀ j, (s.row j).length ≤ K) (W : ∀ j<cap, ∀ k<K, d j k/64%1048576-1<limit)
    (id : Nat) (small : id<cap) (orig : List Nat) (len : orig.length≤K)
    (D r : List Nat) (sub : r⊆orig) (t : Arcs K n) :
    insideArcs cap t=true → ∀ f, arcUsed s d id orig D r t f → f.id<limit :=
  match t with
  | .nil => fun _ f use => by
    obtain ⟨i,hr,rfl⟩ := use
    exact W id small _ (Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (sub hr)) len)
  | .next k child tail => fun ok f use => by
    rcases use with ⟨i,hr,rfl⟩ | h
    · exact W id small _ (Nat.lt_of_lt_of_le
        (List.idxOf_lt_length_of_mem (sub (List.mem_of_mem_take hr))) len)
    · cases e : r.drop k with
      | nil => simp [e] at h
      | cons i rs =>
        rw [e] at h
        rcases h with hc | ht
        · exact bound s d cap limit width W (i::D) child (Bool.and_eq_true_iff.mp ok).1 f hc
        · have sub' : rs⊆orig := fun j hj => sub (List.mem_of_mem_drop
            (show j∈r.drop k by rw [e]; simp [hj]))
          exact boundArcs s d cap limit width W id small orig len D rs sub' tail
            (Bool.and_eq_true_iff.mp ok).2 f ht
termination_by structural t
end

theorem upper {p K n} (good : TrivialMask.Good p) (s : Schema p K) (d : Data)
    (D : List Nat) (t : Shape K n) {raw : Nat → List Nat} {tested limit : Nat}
    (univ : TrivialUpperTree.Universal p raw limit) (bitsAt : Nat → Nat)
    (aligned : ∀i<limit, bitsAt i = bits (raw i))
    (ok : shapeMatch s d bitsAt tested D t=true) (small : ∀ f, used s d D t f → f.id<limit) :
    TrivialMask.count p (TrivialMask.mask D) ≤ n := by
  apply tree_bound good s d D t
  intro f use ids sol
  have within := small f use
  have comp := shapeMatch_sound s d bitsAt tested D t ok f use
  have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp comp).2
  rw [aligned f.id within] at same
  apply (sat_bits _ _).mp
  rw [←same]
  exact (sat_bits _ _).mpr (univ ids sol f.id within)

#print axioms upper
end Census.TrivialForest.IdRange
