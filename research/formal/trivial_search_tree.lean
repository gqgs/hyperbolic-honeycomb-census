import trivial_search_upper_rules
import trivial_search_compact

/-! The arithmetic layer of the whole-table packet. Clause hints can be original
row/polygon facts or consequences of RUP; every clause used here must hold on
every original full selector. Node references are strictly backward. -/
namespace Census.TrivialUpperTree
open TrivialMask TrivialRectangle BitRup.Sparse

abbrev ClauseTable := Nat → List Nat
def Universal (p : Problem) (clauses : ClauseTable) (limit : Nat) : Prop :=
  ∀ ids ∈ fullSolutions p, ∀ j < limit, Satisfies (mask ids).testBit (clauses j)

def premise (seed lit : Nat) := (lit % 2 == 0) && seed.testBit (lit/2)

private theorem premise_false {p : Problem} {seed lit : Nat} {ids : List Nat}
    (sub : Subproblem p seed ids) (h : premise seed lit = true) :
    ¬ BitRup.Lit (mask ids).testBit lit := by
  obtain ⟨even,inSeed⟩ := Bool.and_eq_true_iff.mp h
  have eq := beq_iff_eq.mp even
  have bit := (below_iff _ _).mp sub.2 _ inSeed
  simp [BitRup.Lit,eq,bit]

def excluded (clauses : ClauseTable) (limit seed ref : Nat) : Bool :=
  decide (ref < limit) && (clauses ref).all (premise seed)

theorem excluded_sound {p clauses limit seed ref} (sound : Universal p clauses limit)
    (test : excluded clauses limit seed ref=true) : Impossible p seed := by
  intro ids sub
  obtain ⟨small,all⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨k,mem,lit⟩ := sound ids sub.1 ref (of_decide_eq_true small)
  exact premise_false sub (List.all_eq_true.mp all k mem) lit

structure Mark where
  option : Nat
  ref : Nat
deriving Inhabited

def marking (clauses : ClauseTable) (limit seed : Nat) (m : Mark) :=
  if m.ref=0 then seed.testBit m.option
  else decide (m.ref-1 < limit) &&
    (clauses (m.ref-1)).all (fun k => premise seed k || k==2*m.option+1)

theorem marking_sound {p clauses limit seed ids} (sound : Universal p clauses limit)
    (sub : Subproblem p seed ids) (m : Mark) (test : marking clauses limit seed m=true) :
    (mask ids).testBit m.option=true := by
  unfold marking at test
  split at test
  · exact (below_iff _ _).mp sub.2 _ test
  · obtain ⟨small,hits⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨k,mem,lit⟩ := sound ids sub.1 (m.ref-1) (of_decide_eq_true small)
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hits k mem) with neg | pos
    · exact False.elim (premise_false sub neg lit)
    · have eq := beq_iff_eq.mp pos
      have div : (2*m.option+1)/2=m.option := by omega
      have md : (2*m.option+1)%2=1 := by omega
      simpa [BitRup.Lit,eq,div,md] using lit

def leaf (p : Problem) (clauses : ClauseTable) (limit seed : Nat) (marks : List Mark) :=
  rowOK p (mask (marks.map Mark.option)) && marks.all (marking clauses limit seed)

theorem leaf_sound {p clauses limit seed} (good : Good p) (sound : Universal p clauses limit)
    (marks : List Mark) (ok : leaf p clauses limit seed marks=true) : count p seed ≤ 1 := by
  let full := mask (marks.map Mark.option)
  obtain ⟨rows,all⟩ := Bool.and_eq_true_iff.mp ok
  apply cover_bound good seed [full]
  intro ids sub
  have supported : below full (mask ids)=true := (below_iff _ _).mpr (fun i bit => by
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp (show i ∈ marks.map Mark.option by simpa [full] using bit)
    exact marking_sound sound sub m (List.all_eq_true.mp all m mem))
  exact List.mem_singleton.mpr (TrivialCompact.equality_of_rowOK good sub.1 rows supported)

inductive Edge where
  | exclude (clause : Nat)
  | prior (node : Nat)
deriving Inhabited

inductive Op where
  | finish (marks : List Mark)
  | split (rowIndex : Nat) (edges : List Edge)
deriving Inhabited

structure Node where
  seed : Nat
  bound : Nat
  op : Op
deriving Inhabited

abbrev Nodes := Nat → Node

theorem narrower {p : Problem} {m narrow : Nat} (sub : below m narrow=true) :
    count p narrow ≤ count p m := by
  apply List.countP_mono_left
  intro ids _ h
  exact (below_iff _ _).mpr fun i bit =>
    (below_iff _ _).mp h i ((below_iff _ _).mp sub i bit)

def child (clauses : ClauseTable) (limit : Nat) (nodes : Nodes) (j seed : Nat) : Edge → Option Nat
  | .exclude k => if excluded clauses limit seed k then some 0 else none
  | .prior k => if k<j && below (nodes k).seed seed then some (nodes k).bound else none

private theorem child_sound {p clauses limit nodes j seed k} (sound : Universal p clauses limit)
    (prior : ∀ i<j, count p (nodes i).seed ≤ (nodes i).bound) (op : Edge)
    (run : child clauses limit nodes j seed op = some k) : count p seed ≤ k := by
  cases op with
  | exclude ref =>
    simp only [child] at run
    split at run
    next h =>
      have eq := Option.some.inj run
      exact eq ▸ deadUpper (excluded_sound sound h)
    next => contradiction
  | prior ref =>
    simp only [child] at run
    split at run
    next h =>
      have eq := Option.some.inj run
      obtain ⟨small,sub⟩ := Bool.and_eq_true_iff.mp h
      exact eq ▸ Nat.le_trans (narrower sub) (prior ref (of_decide_eq_true small))
    next => contradiction

def children (clauses : ClauseTable) (limit : Nat) (nodes : Nodes) (j seed : Nat) :
    List Nat → List Edge → Option Nat
  | [], [] => some 0
  | i::r, e::es => do
    let a ← child clauses limit nodes j (2^i ||| seed) e
    let b ← children clauses limit nodes j seed r es
    return a+b
  | _, _ => none

private theorem children_sound {p clauses limit nodes j seed bound} (sound : Universal p clauses limit)
    (prior : ∀ i<j, count p (nodes i).seed ≤ (nodes i).bound) (r : List Nat) (es : List Edge)
    (run : children clauses limit nodes j seed r es=some bound) : upperSum p seed r ≤ bound := by
  induction r generalizing es bound with
  | nil =>
    cases es with
    | nil =>
      have eq := Option.some.inj run
      exact eq ▸ endUpper
    | cons => simp [children] at run
  | cons i r ih =>
    cases es with
    | nil => simp [children] at run
    | cons e es =>
      cases h : child clauses limit nodes j (2^i ||| seed) e with
      | none => simp [children,h] at run
      | some a =>
        cases rest : children clauses limit nodes j seed r es with
        | none => simp [children,h,rest] at run
        | some b =>
          have eq : a+b=bound := by simpa [children,h,rest] using run
          exact eq ▸ addUpper (child_sound sound prior e h) (ih es rest)

def check (p : Problem) (clauses : ClauseTable) (limit : Nat) (nodes : Nodes) (j : Nat) : Bool :=
  let x := nodes j
  match x.op with
  | .finish marks => (x.bound==1) && leaf p clauses limit x.seed marks
  | .split rowIndex es => (p.rows[rowIndex]?).any fun r =>
      children clauses limit nodes j x.seed r es == some x.bound

theorem node_sound {p clauses limit} (good : Good p) (sound : Universal p clauses limit)
    (nodes : Nodes) (j : Nat) (prior : ∀ i<j, count p (nodes i).seed ≤ (nodes i).bound)
    (ok : check p clauses limit nodes j=true) : count p (nodes j).seed ≤ (nodes j).bound := by
  unfold check at ok
  cases kind : (nodes j).op with
  | finish marks =>
    simp only [kind,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1]
    exact leaf_sound good sound marks ok.2
  | split k es =>
    cases get : p.rows[k]? with
    | none => simp [kind,get] at ok
    | some r =>
      have run : children clauses limit nodes j (nodes j).seed r es = some (nodes j).bound := by
        simpa [kind,get] using ok
      exact splitUpper good get (children_sound sound prior r es run)

theorem sound {p clauses limit} (good : Good p) (allClauses : Universal p clauses limit)
    (nodes : Nodes) (stop : Nat) (ok : ∀ i<stop, check p clauses limit nodes i=true)
    (j : Nat) (hj : j<stop) : count p (nodes j).seed ≤ (nodes j).bound := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    exact node_sound good allClauses nodes j (fun k hk => ih k hk (Nat.lt_trans hk hj)) (ok j hj)

theorem root_upper {p clauses limit} (good : Good p) (allClauses : Universal p clauses limit)
    (nodes : Nodes) (j : Nat) (ok : ∀ i<j+1, check p clauses limit nodes i=true)
    (rootSeed : (nodes j).seed=0) : (fullSolutions p).length ≤ (nodes j).bound := by
  have bound := sound good allClauses nodes (j+1) ok j (Nat.lt_succ_self _)
  simpa [rootSeed,TrivialMask.root] using bound

theorem clauses_of_RUP {p : Problem} {rows : ClauseTable} {base first stop : Nat}
    (steps : Nat → BitRup.Step) (initial : Universal p rows first)
    (checks : ∀ i, first ≤ i → i < stop → BitRup.Sparse.pass rows base i (steps i)=true) :
    Universal p rows stop := fun ids sol =>
      BitRup.Sparse.replay (mask ids).testBit rows base first stop steps (initial ids sol) checks

#print axioms sound
#print axioms root_upper
#print axioms clauses_of_RUP
end Census.TrivialUpperTree
