import DirectGeometryRules

/-! A bottom-up proof for the original row tree. A zero child requires a
certified contradiction. Every other child is a previously counted mask
reached by checked option propagation. The row sum includes every option. -/
namespace Census.DirectGeometry
open TrivialMask TrivialRectangle
structure Branch where
  child : Nat
  tape : List Nat
deriving Inhabited
structure Node where
  m : Nat
  total : Nat
  row : Nat
  edges : List Branch
deriving Inhabited

def weight (nodes : Nat → Node) (b : Branch) := if b.child=0 then 0 else (nodes b.child).total

def edgeOK (db : Nat → Rule) (limit : Nat) (nodes : Nat → Node) (j m i : Nat) (b : Branch) : Bool :=
  let after := execute db limit (2^i ||| m) b.tape
  if b.child=0 then after.isNone else decide (b.child<j) && (after == some (nodes b.child).m) && below (2^i ||| m) (nodes b.child).m

def rowEdges (db : Nat → Rule) (limit : Nat) (nodes : Nat → Node) (j m : Nat) :
    List Nat → List Branch → Bool
  | [], [] => true
  | i::is, b::bs => edgeOK db limit nodes j m i b && rowEdges db limit nodes j m is bs
  | _,_ => false

def nodeOK (p : Problem) (db : Nat → Rule) (limit : Nat) (nodes : Nat → Node) (j : Nat) : Bool :=
  let v := nodes j
  if v.row = p.rows.length then rowOK p v.m && (leaf p v.m == v.total)
  else match p.rows[v.row]? with
    | none => false
    | some r => rowEdges db limit nodes j v.m r v.edges && (v.total == (v.edges.map (weight nodes)).sum)

theorem execute_eq {p db limit} (valid : ∀ t<limit, Valid p (db t))
    (m : Nat) (tape : List Nat) {k} (after : execute db limit m tape=some k)
    (grows : below m k=true) : count p m = count p k := by
  apply List.countP_congr
  intro ids sol
  constructor
  · intro yes
    obtain ⟨n,hn,real⟩ := execute_sound valid m tape (ids:=ids) ⟨sol,yes⟩
    exact Option.some.inj (hn.symm.trans after) ▸ real.2
  · intro yes
    exact (below_iff _ _).mpr (fun i bit => (below_iff _ _).mp yes i ((below_iff _ _).mp grows i bit))

private theorem edge_bound {p db limit nodes j m i b}
    (valid : ∀ t<limit, Valid p (db t))
    (prior : ∀ c, 0<c → c<j → count p (nodes c).m = (nodes c).total)
    (ok : edgeOK db limit nodes j m i b=true) :
    count p (2^i ||| m) = weight nodes b := by
  by_cases zero : b.child=0
  · rw [weight,if_pos zero]
    apply zero_of
    intro ids h
    obtain ⟨k,hk,_⟩ := execute_sound valid _ b.tape h
    simp [edgeOK,zero,hk] at ok
  · simp only [edgeOK,if_neg zero,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    rw [weight,if_neg zero]
    exact (execute_eq valid _ _ ok.1.2 ok.2).trans (prior b.child (Nat.zero_lt_of_ne_zero zero) ok.1.1)

private theorem edges_bound {p db limit nodes j m}
    (valid : ∀ t<limit, Valid p (db t))
    (prior : ∀ c, 0<c → c<j → count p (nodes c).m = (nodes c).total)
    (r : List Nat) (bs : List Branch) (ok : rowEdges db limit nodes j m r bs=true) :
    upperSum p m r = (bs.map (weight nodes)).sum := by
  induction r generalizing bs with
  | nil => cases bs with
    | nil => rfl
    | cons b bs => contradiction
  | cons i r ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨a,z⟩ := Bool.and_eq_true_iff.mp ok
      change count p (2^i ||| m) + upperSum p m r = weight nodes b + (bs.map (weight nodes)).sum
      rw [edge_bound valid prior a,ih bs z]

theorem checkedNodes {p db limit nodes} (good : Good p)
    (valid : ∀ t<limit, Valid p (db t)) {last : Nat}
    (ok : ∀ j, 0<j → j≤last → nodeOK p db limit nodes j=true) :
    ∀ j, 0<j → j≤last → count p (nodes j).m = (nodes j).total := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro pos le
    have cert := ok j pos le
    by_cases terminal : (nodes j).row=p.rows.length
    · simp only [nodeOK,if_pos terminal,Bool.and_eq_true,beq_iff_eq] at cert
      exact (TrivialMask.terminal p good _ cert.1).trans cert.2
    · simp only [nodeOK,if_neg terminal] at cert
      cases hr : p.rows[(nodes j).row]? with
      | none => simp [hr] at cert
      | some r =>
        simp only [hr,Bool.and_eq_true,beq_iff_eq] at cert
        rw [cert.2]
        exact (split_count p good _ _ (List.mem_of_getElem? hr)).trans (edges_bound valid
          (fun c cp cl => ih c cl cp (Nat.le_trans (Nat.le_of_lt cl) le)) _ _ cert.1)

#print axioms checkedNodes
end Census.DirectGeometry
