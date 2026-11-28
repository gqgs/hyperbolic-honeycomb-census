/-! Positive splits carry their natural leaf capacity in the type. -/
namespace Census.TrivialForest
mutual
inductive Shape (K : Nat) : Nat → Type where
  | leaf (id : Nat) : Shape K 1
  | split {n} (id : Nat) (rank : Fin K) (arcs : Arcs K n) : Shape K n
inductive Arcs (K : Nat) : Nat → Type where
  | nil : Arcs K 0
  | next {a b} (skip : Nat) (child : Shape K a) (tail : Arcs K b) : Arcs K (a+b)
end

end Census.TrivialForest
