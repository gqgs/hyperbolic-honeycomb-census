import RegisterMarkMeaning
import RegisterGaugeWordData

/-! Two copies of a polygon's dihedral orbit, exchanged by rank three.
Only return at the recorded order is needed, so the unframed orbit may fold. -/
namespace Census.UniversalFace
open RegisterMarks RegisterGauge EndpointRegister

structure Coord where
  side : Bool
  turn : Nat
  odd : Bool
deriving DecidableEq

def origin : Coord := ⟨false,0,false⟩
def flip (c : Coord) : Coord := {c with odd := !c.odd}
def across (c : Coord) : Coord := {c with side := !c.side}
def advance (period : Nat) (c : Coord) : Coord :=
  ⟨c.side, if c.turn+1=period then 0 else c.turn+1, false⟩

structure Data where
  template : Fin 17
  root : Nat
  coordinates : Nat
deriving Inhabited

def coord (d : Data) (i : Nat) : Coord :=
  let w := slot d.coordinates i
  ⟨w.testBit 1,w/4,w.testBit 0⟩

def baseTag (s u : Fin 7) (c : Coord) := if c.side then u else s
def predicted (s u : Fin 7) (c : Coord) := nextOne^[c.turn] (baseTag s u c)
def tag (g : Graph) (i : g.Row) := Fin.ofNat 7 (slot g.tags i.val)
def baseRow (g : Graph) (d : Data) : g.Row := Fin.ofNat _ d.root

def OneEdge (period : Nat) (c d : Coord) : Prop :=
  (c.odd=true ∧ d=advance period c) ∨ (d.odd=true ∧ c=advance period d)
instance (n : Nat) (c d : Coord) : Decidable (OneEdge n c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

def valid (lib : Fin 17 → Graph) (s u : Fin 7) (d : Data) : Bool :=
  let g := lib d.template
  let pos := fun i : g.Row => coord d i.val
  decide (g.omitted=2 ∧ d.root<g.last+1 ∧ pos (baseRow g d)=origin ∧ orderOf s=orderOf u ∧
    ∀ i : g.Row, (pos i).turn<orderOf s ∧ predicted s u (pos i)=tag g i ∧
      pos (g.next i 0)=flip (pos i) ∧ OneEdge (orderOf s) (pos i) (pos (g.next i 1)) ∧
      pos (g.next i 3)=across (pos i))

variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)
def base (q : Fin p.n) (side : Bool) := if side then a.rank 3 q else q
def eval (q : Fin p.n) (c : Coord) : Fin p.n :=
  let y := a.faceStep^[c.turn] (base a q c.side)
  if c.odd then a.rank 0 y else y

private theorem tauTag (x : Fin p.n) : stateType (a.rank 0 x)=stateType x :=
  congrArg (Fin.ofNat 7) (a.preserves_tag x).symm

private theorem next_unique : ∀ s t : Fin 7, legal s 1 t → t=nextOne s := by decide +kernel

include hp in
private theorem tag_turn (x : Fin p.n) : stateType (a.faceStep x)=nextOne (stateType x) :=
  (next_unique _ _ (allowed hp a 1 (a.rank 0 x))).trans (congrArg nextOne (tauTag a x))

include hp in
private theorem observed (n : Nat) (x : Fin p.n) :
    stateType (a.faceStep^[n] x)=nextOne^[n] (stateType x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',tag_turn hp a,ih,Function.iterate_succ_apply']

include hp in
theorem eval_tag (q : Fin p.n) (c : Coord) :
    stateType (eval a q c) = predicted (stateType q) (stateType (a.rank 3 q)) c := by
  have bt : stateType (base a q c.side) = baseTag (stateType q) (stateType (a.rank 3 q)) c := by
    cases h : c.side <;> simp [base,baseTag,h]
  cases o : c.odd <;> simp [eval,predicted,o,tauTag,observed hp a,bt]

private theorem flip_step (q : Fin p.n) (c : Coord) :
    eval a q (flip c)=a.rank 0 (eval a q c) := by
  cases h : c.odd <;> simp [eval,flip,h]
  exact (a.rank_back 0 _).symm

private theorem side_step (q : Fin p.n) (c : Coord) :
    eval a q (across c)=a.rank 3 (eval a q c) := by
  have commute : Function.Commute a.faceStep (a.rank 3) := fun x => by
    change a.rank 1 (a.rank 0 (a.rank 3 x)) = a.rank 3 (a.rank 1 (a.rank 0 x))
    rw [a.commute03 x,a.commute13 (a.rank 0 x)]
  have baseOther : base a q (!c.side)=a.rank 3 (base a q c.side) := by
    cases h : c.side <;> simp [base]
    exact (a.rank_back 3 _).symm
  have turn := commute.iterate_left c.turn (base a q c.side)
  cases h : c.odd <;> simp [eval,across,h,baseOther,turn]
  exact a.commute03 _

private theorem one_step (q : Fin p.n) (period : Nat)
    (closed : ∀ b, a.faceStep^[period] (base a q b) = base a q b)
    {c d : Coord} (edge : OneEdge period c d) :
    eval a q d = a.rank 1 (eval a q c) := by
  have positive (v : Coord) (odd : v.odd=true) :
      eval a q (advance period v)=a.rank 1 (eval a q v) := by
    change a.faceStep^[if v.turn+1=period then 0 else v.turn+1] (base a q v.side) = _
    rw [show eval a q v = a.rank 0 (a.faceStep^[v.turn] (base a q v.side)) by simp [eval,odd]]
    change _=a.faceStep (a.faceStep^[v.turn] (base a q v.side))
    rw [←Function.iterate_succ_apply' a.faceStep v.turn (base a q v.side)]
    by_cases wrap : v.turn+1=period
    · simp [wrap,closed]
    · simp [wrap]
  rcases edge with ⟨o,rfl⟩ | ⟨o,rfl⟩
  · exact positive _ o
  · exact (a.rank_back 1 _).symm.trans (congrArg (a.rank 1) (positive _ o).symm)

def locate {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {lib : Fin 17 → Graph} (q : Fin p.n) (d : Data)
    (ok : valid lib (stateType q) (stateType (a.rank 3 q)) d = true) :
    Located a lib 2 q := by
  obtain ⟨skipEq,_,root,period,rows⟩ := of_decide_eq_true ok
  let g := lib d.template
  have closed (b : Bool) :
      a.faceStep^[orderOf (stateType q)] (base a q b)=base a q b := by
    cases b with
    | false => simpa only [base,Bool.false_eq_true,if_false,order_exact hp] using a.polygon_return q
    | true =>
      change a.faceStep^[orderOf (stateType q)] (a.rank 3 q)=a.rank 3 q
      rw [period,order_exact hp]
      exact a.polygon_return _
  refine ⟨d.template,skipEq,fun i => eval a q (coord d i.val),baseRow g d,?_,?_,?_⟩
  · exact (congrArg (eval a q) root).trans rfl
  · intro i
    exact (eval_tag hp a q _).trans (rows i).2.1
  · intro i r hr
    fin_cases r
    · exact (congrArg (eval a q) (rows i).2.2.1).trans (flip_step a q _)
    · exact one_step a q _ closed (rows i).2.2.2.1
    · exact (hr rfl).elim
    · exact (congrArg (eval a q) (rows i).2.2.2.2).trans (side_step a q _)

#print axioms locate
end Census.UniversalFace
