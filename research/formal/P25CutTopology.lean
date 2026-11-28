import trivial_search_global_cut
import trivial_search_global_range

namespace Census.TrivialForest.CutTopology
open GlobalCut IdRange

mutual
def localOK {K n} (cap : Nat) : Region K n → Bool
  | .graft _ => true
  | .leaf i => decide (i<cap)
  | .split i _ a => decide (i<cap) && localArms cap a
def localArms {K n} (cap : Nat) : Arms K n → Bool
  | .nil => true
  | .next _ a b => localOK cap a && localArms cap b
end

mutual
def children {K n} (cap : Nat) : Region K n → Prop
  | .graft t => inside cap t=true
  | .leaf _ => True
  | .split _ _ a => childArms cap a
def childArms {K n} (cap : Nat) : Arms K n → Prop
  | .nil => True
  | .next _ a b => children cap a ∧ childArms cap b
end

mutual
theorem good {K n} (cap : Nat) (t : Region K n) :
    localOK cap t=true → children cap t → inside cap (flatten t)=true :=
  match t with
  | .graft _ => fun _ h=>h
  | .leaf _ => fun h _=>h
  | .split _ _ a => fun h H=>Bool.and_eq_true_iff.mpr
     ⟨(Bool.and_eq_true_iff.mp h).1,goodArms cap a (Bool.and_eq_true_iff.mp h).2 H⟩
termination_by structural t
theorem goodArms {K n} (cap : Nat) (a : Arms K n) :
    localArms cap a=true → childArms cap a → insideArcs cap (flattenArms a)=true :=
  match a with
  | .nil => fun _ _=>rfl
  | .next _ t ts => fun h H=>Bool.and_eq_true_iff.mpr
    ⟨good cap t (Bool.and_eq_true_iff.mp h).1 H.1,
     goodArms cap ts (Bool.and_eq_true_iff.mp h).2 H.2⟩
termination_by structural a
end

#print axioms good
end Census.TrivialForest.CutTopology
