import Finite

/-! Exact, proof-irrelevant reflection of finite geometric template markings.
The declared graph has one row for each independently placed template flag.
Target state labels may repeat. All directed rank transitions, all tags,
and one root above every target state and rank are checked. -/
namespace Census.RegisterMarks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Graph where
  omitted : Fin 4
  last : Nat
  tags : Nat
  edges : Array Nat
  deriving Inhabited

abbrev Graph.Row (g : Graph) := Fin (g.last+1)
def Graph.next (g : Graph) (i : g.Row) (r : Fin 4) : g.Row :=
  Fin.ofNat _ (slot (g.edges.getD r.val 0) i.val)

structure Chart where
  template : Fin 17
  image : Nat
  deriving Inhabited

structure Witness where
  endpoint : Nat
  charts : Array Chart
  selection : Nat
  roots : Nat

def move (p : Problem) (e : Nat) (r : Fin 4) : Nat :=
  match r.val with
  | 0 => e
  | 1 => p.s₁
  | 2 => p.s₂
  | _ => p.s₃

def chartPass (lib : Fin 17 → Graph) (p : Problem) (e : Nat) (m : Chart) : Bool :=
  let g := lib m.template
  (List.finRange (g.last+1)).all fun i =>
    let q := slot m.image i.val
    decide (q < p.n ∧ slot p.tags q = slot g.tags i.val ∧ ∀ r : Fin 4, r ≠ g.omitted →
      slot m.image (g.next i r).val = slot (move p e r) q)

def pick (p : Problem) (w : Witness) (r : Fin 4) (q : Fin p.n) : Nat :=
  slot w.selection (p.n*r.val + q.val)

def anchor (p : Problem) (w : Witness) (r : Fin 4) (q : Fin p.n) : Nat :=
  slot w.roots (p.n*r.val + q.val)

def passes (lib : Fin 17 → Graph) (p : Problem) (w : Witness) : Bool :=
  w.charts.toList.all (chartPass lib p w.endpoint) &&
    decide (∀ (r : Fin 4) (q : Fin p.n),
      let i := pick p w r q
      let m := w.charts.getD i default
      let a := anchor p w r q
      i < w.charts.size ∧ (lib m.template).omitted = r ∧
        a < (lib m.template).last+1 ∧ slot m.image a = q.val)

theorem witness_of_all {p : Problem} {ms : List Witness} {lib : Fin 17 → Graph}
    (all : (fullSolutions p).all (fun ids =>
      ((assembled p ids).any fun e => ms.any fun m => m.endpoint == e)) = true)
    (pass : ∀ m ∈ ms, passes lib p m = true) {ids} (good : ids ∈ fullSolutions p) :
    ∃ m, assembled p ids = some m.endpoint ∧ passes lib p m = true := by
  have cert := List.all_eq_true.mp all ids good
  cases he : assembled p ids with
  | none => simp [he] at cert
  | some e =>
    rw [he] at cert
    obtain ⟨m,hm,heq⟩ := List.any_eq_true.mp cert
    exact ⟨m, congrArg some (beq_iff_eq.mp heq).symm, pass m hm⟩

end Census.RegisterMarks
