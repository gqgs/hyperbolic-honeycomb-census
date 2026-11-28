import SelectorCNFSemantics
import Std.Sat.CNF

namespace Census.SelectorCNF
open Std.Sat

inductive Var where
  | base (b : Base)
  | initial (xs : List Base)
deriving DecidableEq, BEq, Inhabited

def Var.value (ids : List Nat) (p : Problem) (e : Nat) : Var → Bool
  | .base b => b.value ids p e
  | .initial xs => xs.any (Base.value ids p e)

def opt (i : Nat) := Var.base (.option i)
def sec (x y : Nat) := Var.base (.second x y)
def half (x y : Nat) := Var.base (middle x y)
def part (g : Group) (ks : List Nat) := Var.initial (ks.map g.atom)
def closing (p : Problem) (z x : Nat) :=
  (selectedRow p z).filter (fun i => target p i z == x)

inductive Rule where
  | row (x : Nat)
  | clash (g : Group) (old : List Nat) (i : Nat)
  | insert (g : Group) (old : List Nat) (i : Nat)
  | carry (g : Group) (old : List Nat) (i : Nat)
  | triangle (x y z a b : Nat)
  | square (x y z a b : Nat)
  | hexStart (x y z a b : Nat)
  | hexEnd (x y z a : Nat)
  | block (xs : List Nat)
deriving Inhabited

def Rule.premises : Rule → List Var
  | .row _ => []
  | .clash g xs i => [part g xs, .base (g.atom i)]
  | .insert g _ i => [.base (g.atom i)]
  | .carry g xs _ => [part g xs]
  | .triangle _ _ _ a b | .square _ _ _ a b | .hexStart _ _ _ a b => [opt a,opt b]
  | .hexEnd x y _ a => [sec x y,opt a]
  | .block xs => xs.map opt

def Rule.heads (p : Problem) : Rule → List Var
  | .row x => (selectedRow p x).map opt
  | .clash .. | .block _ => []
  | .insert g xs i | .carry g xs i => [part g (xs++[i])]
  | .triangle x _ z _ _ => (closing p z x).map opt
  | .square x _ z _ _ | .hexEnd x _ z _ => [half x z]
  | .hexStart x _ z _ _ => [sec x z]

def Hop (p : Problem) (x i y : Nat) := x < p.n ∧ i ∈ selectedRow p x ∧ target p i x = y
instance (p : Problem) (x i y : Nat) : Decidable (Hop p x i y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Rule.OK (p : Problem) (bans : List (List Nat)) : Rule → Prop
  | .row x => x < p.n
  | .clash g xs i => g.allows p i = true ∧ xs.all (g.allows p) = true ∧ i ∉ xs
  | .insert .. | .carry .. => True
  | .triangle x y z a b => order p x = 3 ∧ Hop p x a y ∧ Hop p y b z
  | .square x y z a b => order p x = 4 ∧ Hop p x a y ∧ Hop p y b z
  | .hexStart x y z a b => order p x = 6 ∧ Hop p x a y ∧ Hop p y b z
  | .hexEnd x y z a => x < p.n ∧ order p x = 6 ∧ Hop p y a z
  | .block xs => xs ∈ bans

instance (p : Problem) (bans : List (List Nat)) (r : Rule) : Decidable (r.OK p bans) := by
  cases r <;> unfold Rule.OK <;> infer_instance

def Avoids (ids : List Nat) (bans : List (List Nat)) := ∀ b ∈ bans, ∃ i ∈ b, i ∉ ids

variable {p : Problem} {ids : List Nat} {e : Nat} (m : Model p ids e)
include m

private theorem getStep {x i y} (h : Hop p x i y) (v : (opt i).value ids p e = true) :
    step p e x = y := (chosenStep m h.1 h.2.1 (of_decide_eq_true v)).trans h.2.2

private theorem twoSteps {x y z a b} (u : Hop p x a y) (v : Hop p y b z)
    (h : ∀ t ∈ [opt a,opt b], t.value ids p e = true) :
    step p e x = y ∧ step p e y = z :=
  ⟨getStep m u (h _ (by simp)),getStep m v (h _ (by simp))⟩

/-- If the negative premises all fail to satisfy a clause, a positive
literal must satisfy it. Covers every clause family of audit_sat.encode,
including sequential prefix auxiliaries and projected model blockers. -/
theorem consequence {bans : List (List Nat)} (avoids : Avoids ids bans) (r : Rule) (ok : r.OK p bans)
    (h : ∀ v ∈ r.premises, v.value ids p e = true) :
    ∃ v ∈ r.heads p, v.value ids p e = true := by
  cases r with
  | row x =>
    obtain ⟨i,hr,hi⟩ := rowHit m ok
    exact ⟨_,List.mem_map.mpr ⟨i,hr,rfl⟩,decide_eq_true hi⟩
  | clash g old i =>
    obtain ⟨okI,okOld,fresh⟩ := ok
    have before : (old.map g.atom).any (Base.value ids p e) = true :=
      h (part g old) (by simp [Rule.premises])
    obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp before
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    have now := h (.base (g.atom i)) (by simp [Rule.premises])
    exact False.elim (fresh ((group_unique m g j i
      (List.all_eq_true.mp okOld j hj) okI hit now) ▸ hj))
  | insert g old i =>
    refine ⟨_,List.mem_singleton_self _,List.any_eq_true.mpr ⟨g.atom i,?_,h (.base (g.atom i)) (by simp [Rule.premises])⟩⟩
    exact List.mem_map.mpr ⟨i,by simp,rfl⟩
  | carry g old i =>
    have before : (old.map g.atom).any (Base.value ids p e) = true := h (part g old) (by simp [Rule.premises])
    obtain ⟨v,hv,hval⟩ := List.any_eq_true.mp before
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact ⟨_,List.mem_singleton_self _,List.any_eq_true.mpr
      ⟨_,List.mem_map.mpr ⟨j,List.mem_append_left _ hj,rfl⟩,hval⟩⟩
  | triangle x y z a b =>
    obtain ⟨tag,s,t⟩ := ok
    obtain ⟨xy,yz⟩ := twoSteps m s t h
    have eq := polygon m s.1
    rw [tag] at eq
    change step p e (step p e (step p e x)) = x at eq
    rw [xy,yz] at eq
    have bound := yz ▸ (step_order m t.1).1
    obtain ⟨i,hr,hi⟩ := rowHit m bound
    have lands := (chosenStep m bound hr hi).symm.trans eq
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr lands⟩,rfl⟩,decide_eq_true hi⟩
  | square x y z a b =>
    obtain ⟨tag,s,t⟩ := ok
    obtain ⟨xy,yz⟩ := twoSteps m s t h
    refine ⟨_,List.mem_singleton_self _,(middle_value m x z).mpr ⟨s.1,Or.inl tag,?_⟩⟩
    rw [tag]; change step p e (step p e x)=z; rw [xy,yz]
  | hexStart x y z a b =>
    obtain ⟨_,s,t⟩ := ok
    obtain ⟨xy,yz⟩ := twoSteps m s t h
    refine ⟨_,List.mem_singleton_self _,decide_eq_true ?_⟩
    change step p e (step p e x)=z; rw [xy,yz]
  | hexEnd x y z a =>
    obtain ⟨bound,tag,t⟩ := ok
    have xy : walk p e 2 x = y := of_decide_eq_true (h (sec x y) (by simp [Rule.premises]))
    have yz := getStep m t (h (opt a) (by simp [Rule.premises]))
    refine ⟨_,List.mem_singleton_self _,(middle_value m x z).mpr ⟨bound,Or.inr tag,?_⟩⟩
    rw [tag]; change step p e (walk p e 2 x)=z; rw [xy,yz]
  | block xs =>
    obtain ⟨i,hi,no⟩ := avoids xs ok
    exact False.elim (no (of_decide_eq_true (h (opt i) (List.mem_map.mpr ⟨i,hi,rfl⟩))))

def Rule.literals (p : Problem) (r : Rule) : List (Var × Bool) :=
  (r.premises.map (fun v => (v,false))) ++ ((r.heads p).map (fun v => (v,true)))

def decodeClause (naming : Nat → Var) (c : CNF.Clause Nat) :=
  c.map fun t => (naming t.1,t.2)

/-- Literal order and DIMACS numbering are explicit. An arbitrary checked
subset suffices when its refutation is independently verified. -/
theorem clause_sound {bans : List (List Nat)} (avoids : Avoids ids bans)
    (r : Rule) (ok : r.OK p bans) (naming : Nat → Var) (c : CNF.Clause Nat)
    (same : decodeClause naming c = r.literals p) :
    c.eval (fun i => (naming i).value ids p e) = true := by
  have trueLit : ∃ v b, (v,b) ∈ r.literals p ∧ v.value ids p e = b := by
    by_cases pre : ∀ v ∈ r.premises, v.value ids p e = true
    · obtain ⟨v,hv,h⟩ := consequence m avoids r ok pre
      exact ⟨v,true,List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩),h⟩
    · obtain ⟨v,hv,h⟩ : ∃ v ∈ r.premises, v.value ids p e ≠ true := by simpa using pre
      exact ⟨v,false,List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩),Bool.eq_false_iff.mpr h⟩
  obtain ⟨v,b,hv,hit⟩ := trueLit
  rw [← same] at hv
  obtain ⟨⟨i,sign⟩,hc,eq⟩ := List.mem_map.mp hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact List.any_eq_true.mpr ⟨(i,sign),hc,beq_iff_eq.mpr hit⟩

def Certified (p : Problem) (bans : List (List Nat)) (naming : Nat → Var) (C : CNF Nat) : Prop :=
  ∀ c ∈ C, ∃ r : Rule, r.OK p bans ∧ decodeClause naming c = r.literals p

omit m in
theorem valid_model {p : Problem} {ids : List Nat} {bans : List (List Nat)}
    (cl : PositiveSearch.clean p = true) (co : coherent p = true) (v : valid p ids = true)
    (avoids : Avoids ids bans) {C : CNF Nat} {naming : Nat → Var} (cert : Certified p bans naming C) :
    ∃ a : Nat → Bool, C.eval a = true ∧
      ∀ j i, naming j = opt i → (a j = true ↔ i ∈ ids) := by
  obtain ⟨e,mm⟩ := model_of_valid cl co v
  refine ⟨fun i => (naming i).value ids p e,List.all_eq_true.mpr ?_,?_⟩
  · intro c hc
    obtain ⟨r,ok,eq⟩ := cert c hc
    exact clause_sound mm avoids r ok naming c eq
  · intro j i name
    change (naming j).value ids p e = true ↔ i ∈ ids
    rw [name]
    exact decide_eq_true_iff

omit m in
theorem blocked_complete {p : Problem} (cl : PositiveSearch.clean p = true) (co : coherent p = true)
    {bans : List (List Nat)} {naming : Nat → Var} {C : CNF Nat} (cert : Certified p bans naming C)
    (unsat : C.Unsat) {ids : List Nat} (v : valid p ids = true) :
    ∃ b ∈ bans, ∀ i ∈ b, i ∈ ids := by
  apply Classical.byContradiction
  intro denied
  have av : Avoids ids bans := by
    intro b hb
    apply Classical.byContradiction
    intro missing
    apply denied
    exact ⟨b,hb,by simpa using missing⟩
  obtain ⟨a,ok,_⟩ := valid_model cl co v av cert
  exact Bool.noConfusion (ok.symm.trans (unsat a))

omit m in
/-- A checked blocked covering selects exactly the same endpoint at every
actual flag. No uniqueness of the prefix-auxiliary SAT assignment is needed. -/
theorem equal_lanes_of_block {p : Problem} {ids b : List Nat} {e v : Nat}
    (src : Model p ids e) (blocked : Model p b v) (sub : ∀ i ∈ b, i ∈ ids)
    (x : Nat) (hx : x < p.n) : slot e x = slot v x := by
  obtain ⟨i,row,mem⟩ := rowHit blocked hx
  obtain ⟨range,bit⟩ := List.mem_filter.mp row
  have hi := List.mem_range.mp range
  let s := p.options[i]
  have optEq : p.options[i]? = some s := Array.getElem?_eq_getElem hi
  have active : s.domain.testBit x = true := by simpa [EndpointPartition.active,optEq] using bit
  exact (PositiveSearch.installed_lane src.clean src.assembly (sub _ mem) hx optEq active).trans
    (PositiveSearch.installed_lane blocked.clean blocked.assembly mem hx optEq active).symm

#print axioms equal_lanes_of_block
#print axioms valid_model
#print axioms blocked_complete
end Census.SelectorCNF
