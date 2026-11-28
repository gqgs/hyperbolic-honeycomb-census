import Std.Sat.CNF
namespace Census.RUP
open Std.Sat
abbrev Lit := Nat × Bool
abbrev Cl := CNF.Clause Nat
def flip (l : Lit) : Lit := (l.1,!l.2)
def Holds (a : Nat → Bool) (l : Lit) := a l.1 = l.2

theorem conflict {a l} (h : Holds a l) : ¬ Holds a (flip l) := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [Holds,flip]

theorem trueClause (a) (c : Cl) : c.eval a = true ↔ ∃ l ∈ c, Holds a l := by
  simp [CNF.Clause.eval,Holds]

/-- Each hint must close the branch or contain just one literal whose negation
has not been established. No search result from the SAT solver is trusted. -/
def propagate (known : List Lit) : List Cl → Bool
  | [] => false
  | c :: cs =>
    match c.filter (fun l => !known.contains (flip l)) with
    | [] => true
    | [l] => propagate (l::known) cs
    | _ => false

theorem propagate_sound (a : Nat → Bool) (known : List Lit) (cs : List Cl)
    (hK : ∀ l ∈ known, Holds a l) (hC : ∀ c ∈ cs, c.eval a = true) :
    propagate known cs = false := by
  induction cs generalizing known with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨l,hl,good⟩ := (trueClause a c).mp (hC c (by simp))
    have notKnown : flip l ∉ known := fun h => conflict good (hK _ h)
    have present : l ∈ c.filter (fun t => !known.contains (flip t)) :=
      List.mem_filter.mpr ⟨hl,by simpa using notKnown⟩
    unfold propagate
    split
    next h => rw [h] at present; contradiction
    next u h =>
      rw [h] at present
      have eq : l=u := by simpa using present
      subst u
      apply ih
      · intro t ht
        rcases List.mem_cons.mp ht with e|e
        · simpa [e] using good
        · exact hK _ e
      · exact fun t ht => hC t (List.mem_cons_of_mem _ ht)
    next => rfl

structure Step where
  clause : Cl
  hints : List Nat

def selected (cs : List Cl) (ids : List Nat) : List Cl :=
  ids.filterMap fun i => cs[i]?

def verify (cs : List Cl) : List Step → Bool
  | [] => cs.contains []
  | s::ss => propagate (s.clause.map flip) (selected cs s.hints) &&
             verify (cs ++ [s.clause]) ss

theorem verify_sound (cs : CNF Nat) (ss : List Step) (v : verify cs ss = true) :
    cs.Unsat := by
  intro a
  cases e : cs.eval a with
  | false => rfl
  | true =>
    exfalso
    induction ss generalizing cs with
    | nil =>
      have h : ([] : Cl) ∈ cs := by simpa [verify] using v
      have := List.all_eq_true.mp e [] h
      contradiction
    | cons s ss ih =>
      obtain ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp v
      have good : s.clause.eval a = true := by
        cases he : s.clause.eval a with
        | true => rfl
        | false =>
          exfalso
          have k : ∀ l ∈ s.clause.map flip, Holds a l := by
            intro l hl
            obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
            have nu : ¬ Holds a u := fun h => by
              have := (trueClause a s.clause).mpr ⟨u,hu,h⟩
              simp_all
            rcases u with ⟨i,b⟩
            cases b <;> cases z : a i <;> simp_all [Holds,flip]
          have h := propagate_sound a (s.clause.map flip) (selected cs s.hints) k (by
            intro t ht
            obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp ht
            exact List.all_eq_true.mp e t (List.mem_of_getElem? hi))
          rw [h] at hp
          contradiction
      exact ih _ hv (by simp [CNF.eval_append,e,good])

end Census.RUP
