import Mathlib.Data.List.Basic
import Std

namespace Census.LocalFanTrace

structure Face where
  a : Nat
  b : Nat
  c : Nat
  shape : Nat
  u : Nat
  v : Nat
  w : Nat
deriving Repr, Inhabited, DecidableEq

def Face.corner (f : Face) (v j : Nat) : Bool :=
  (v==f.a && j==f.u) || (v==f.b && j==f.v) || (v==f.c && j==f.w)

structure Wall where
  source : Nat
  a : Nat
  b : Nat
  options : List Nat
deriving Repr, Inhabited

inductive Action
  | stock (k : Nat) (ids : List Nat)
  | fan (v : Nat) (ids : List Nat)
  | leaf (i : Nat)
  | split (wall : Nat) (children : List (Nat × Nat))
deriving Repr, Inhabited

structure Node where
  mask : Nat
  action : Action
deriving Repr, Inhabited

structure Data where
  face : Nat → Face
  wallCount : Nat
  wall : Nat → Wall
  node : Nat → Node
  target : Nat → Nat

def stockSize (k : Nat) := if k=0 then 8 else 24
def capacities : List (List Nat) :=
  [[1,2,2,0,0],[1,2,0,1,2],[0,0,4,2,0],[0,0,2,3,2],[0,0,0,4,4]]

def group (d : Data) (v j : Nat) (xs : List Nat) :=
  xs.filter (fun i => (d.face i).corner v j)

def fits (d : Data) (v : Nat) (xs : List Nat) := capacities.any (fun cap =>
  (List.range 5).all (fun j => decide ((group d v j xs).length ≤ cap[j]!)))

/-- Elementary restrictions on a set of named coordinate faces. The
stock and fan fields apply to distinct partial sets, so they also hold when
some faces of the complete sphere lie outside the finite dictionary. -/
structure Model (d : Data) (present : Nat → Prop) : Prop where
  across : ∀ i, i<d.wallCount → present (d.wall i).source → ∃ j∈(d.wall i).options, present j
  stock : ∀ k (xs : List Nat), xs.Nodup → (∀ i∈xs, present i ∧ (d.face i).shape=k) →
    xs.length≤stockSize k
  fan : ∀ v (xs : List Nat), xs.Nodup → (∀ i∈xs, present i) → fits d v xs=true

def Live (present : Nat → Prop) (m : Nat) := ∀ i, m.testBit i=true → present i
def Found (d : Data) (present : Nat → Prop) := ∃ j<35, Live present (d.target j)

private theorem extend {v : Nat → Prop} {m j} (p : Live v m) (h : v j) : Live v (m ||| 2^j) := by
  intro t bit
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at bit
  rcases bit with old|eq
  · exact p t old
  · exact eq ▸ h

def legal (d : Data) (i : Nat) : Bool :=
  let n := d.node i
  match n.action with
  | .stock k xs => decide xs.Nodup && xs.all (fun j => n.mask.testBit j && (d.face j).shape==k) &&
      decide (stockSize k<xs.length)
  | .fan v xs => decide xs.Nodup && xs.all n.mask.testBit && !fits d v xs
  | .leaf j => decide (j<35) && n.mask==d.target j
  | .split r cs => decide (r<d.wallCount) && n.mask.testBit (d.wall r).source && (cs.map Prod.fst == (d.wall r).options) &&
      cs.all (fun (j,t) => decide (t<i) && ((d.node t).mask == (n.mask ||| 2^j)))

theorem node_sound {d : Data} {v : Nat → Prop} (M : Model d v) (i : Nat)
    (ok : ∀ j≤i, legal d j=true) (p : Live v (d.node i).mask) : Found d v := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h := ok i le_rfl
    unfold legal at h
    dsimp only at h
    split at h
    next k xs eq =>
      obtain ⟨⟨nd,all⟩,hi⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
      exact False.elim ((Nat.not_lt.mpr (M.stock k xs (of_decide_eq_true nd) (fun j mem => by
        obtain ⟨bit,kt⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ mem)
        exact ⟨p j bit,beq_iff_eq.mp kt⟩))) (of_decide_eq_true hi))
    next vtx xs eq =>
      obtain ⟨⟨nd,all⟩,bad⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
      have yes := M.fan vtx xs (of_decide_eq_true nd) (fun j mem => p j (List.all_eq_true.mp all _ mem))
      simp [yes] at bad
    next j eq =>
      obtain ⟨lt,hit⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨j,of_decide_eq_true lt,beq_iff_eq.mp hit ▸ p⟩
    next r cs eq =>
      obtain ⟨⟨⟨bound,bit⟩,rs⟩,all⟩ := h |> Bool.and_eq_true_iff.mp |>.imp_left (fun z => (Bool.and_eq_true_iff.mp z).imp_left Bool.and_eq_true_iff.mp)
      obtain ⟨a,mem,yes⟩ := M.across r (of_decide_eq_true bound) (p _ bit)
      rw [←beq_iff_eq.mp rs] at mem
      obtain ⟨⟨j,t⟩,edge,rfl⟩ := List.mem_map.mp mem
      obtain ⟨small,seed⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ edge)
      have lt := of_decide_eq_true small
      apply ih t lt (fun x hx => ok x (le_trans hx (Nat.le_of_lt lt)))
      rw [beq_iff_eq.mp seed]
      exact extend p yes

#print axioms node_sound
end Census.LocalFanTrace
