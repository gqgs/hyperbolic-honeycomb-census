import trivial_search_forest_align

/-! A cut certifies the canonical clause alignment of a connected region of a
forest. Previously checked subtrees enter only through their actual shape,
ancestor path and signed-dictionary comparison. -/
namespace Census.TrivialForest.GlobalCut

mutual
inductive Region (K : Nat) : Nat → Type where
  | graft {n} (t : Shape K n) : Region K n
  | leaf (id : Nat) : Region K 1
  | split {n} (id : Nat) (rk : Fin K) (rs : Arms K n) : Region K n
inductive Arms (K : Nat) : Nat → Type where
  | nil : Arms K 0
  | next {a b} (skip : Nat) (t : Region K a) (tail : Arms K b) : Arms K (a+b)
end

mutual
def flatten {K n} : Region K n → Shape K n
  | .graft t => t
  | .leaf id => .leaf id
  | .split id rk rs => .split id rk (flattenArms rs)
def flattenArms {K n} : Arms K n → Arcs K n
  | .nil => .nil
  | .next k t ts => .next k (flatten t) (flattenArms ts)
end

def Holds : List Prop → Prop
  | [] => True
  | p::ps => p ∧ Holds ps

private theorem holds_append (x y : List Prop) : Holds (x++y) ↔ Holds x ∧ Holds y := by
  induction x with
  | nil => simp [Holds]
  | cons a x ih => simp [Holds,ih,and_assoc]

mutual
def pending {p K n} (s : Schema p K) (d : Data) (raw : Nat → Nat) (lim : Nat)
    (D : List Nat) : Region K n → List Prop
  | .graft t => [shapeMatch s d raw lim D t=true]
  | .leaf _ => []
  | .split _ rk rs => pendingArms s d raw lim D (s.row rk) rs
def pendingArms {p K n} (s : Schema p K) (d : Data) (raw : Nat → Nat) (lim : Nat)
    (D r : List Nat) : Arms K n → List Prop
  | .nil => []
  | .next k t tail =>
    match r.drop k with
    | [] => []
    | i::rs => pending s d raw lim (i::D) t ++ pendingArms s d raw lim D rs tail
end

mutual
def check {p K n} (s : Schema p K) (d : Data) (raw : Nat → Nat) (lim : Nat)
    (D : List Nat) : Region K n → Bool
  | .graft _ => true
  | .leaf id => leafMatch s d id D raw lim
  | .split id rk rs => checkArms s d raw lim id (s.row rk) D (s.row rk) rs
def checkArms {p K n} (s : Schema p K) (d : Data) (raw : Nat → Nat) (lim id : Nat)
    (orig D r : List Nat) : Arms K n → Bool
  | .nil => r.all (fun i => factMatch raw lim (negFact d id orig D i))
  | .next k t tail =>
    (r.take k).all (fun i => factMatch raw lim (negFact d id orig D i)) &&
    match r.drop k with
    | [] => true
    | i::rs => check s d raw lim (i::D) t && checkArms s d raw lim id orig D rs tail
end

mutual
theorem resolve {p K n} (s : Schema p K) (d : Data) (raw : Nat → Nat) (lim : Nat)
    (D : List Nat) (cut : Region K n) :
    check s d raw lim D cut=true → Holds (pending s d raw lim D cut) →
    shapeMatch s d raw lim D (flatten cut)=true :=
  match cut with
  | .graft _ => fun _ h => h.1
  | .leaf _ => fun h _ => h
  | .split id rk rs => fun h g => resolveArms s d raw lim id (s.row rk) D (s.row rk) rs h g
termination_by structural cut
theorem resolveArms {p K n} (s : Schema p K) (d : Data) (raw : Nat → Nat) (lim id : Nat)
    (orig D r : List Nat) (cut : Arms K n) :
    checkArms s d raw lim id orig D r cut=true → Holds (pendingArms s d raw lim D r cut) →
    arcMatch s d raw lim id orig D r (flattenArms cut)=true :=
  match cut with
  | .nil => fun h _ => h
  | .next k t tail => fun h g => by
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    apply Bool.and_eq_true_iff.mpr
    refine ⟨left,?_⟩
    cases e : r.drop k with
    | nil => rfl
    | cons i rs =>
      rw [e] at right
      have P := (holds_append _ _).mp (show Holds (pending s d raw lim (i::D) t ++ pendingArms s d raw lim D rs tail) from by
        simpa [pendingArms,e] using g)
      exact Bool.and_eq_true_iff.mpr
        ⟨resolve s d raw lim (i::D) t (Bool.and_eq_true_iff.mp right).1 P.1,
         resolveArms s d raw lim id orig D rs tail (Bool.and_eq_true_iff.mp right).2 P.2⟩
termination_by structural cut
end

#print axioms resolve
end Census.TrivialForest.GlobalCut
