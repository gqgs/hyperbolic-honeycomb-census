import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Relation

/-! A reachable flag label consists of a finite-state observation and an
actual group-valued placement. Rank transitions multiply the placement on
the right. Closed rank walks act on the left on the entire reachable graph.
No discrete action, local star, or geometric covering is required here. -/
namespace Census.EndpointContinuation
open Set

variable {Q R G : Type*} [Group G]

structure System (Q R G : Type*) [Group G] where
  next : R → Q → Q
  shift : R → Q → G
  reverseState : ∀ r q, next r (next r q) = q
  reverseFrame : ∀ r q, shift r q * shift r (next r q) = 1

namespace System
variable (A : System Q R G)

/-- A flag label remembers both its state and its entire ordered frame. -/
abbrev Label (Q G : Type*) := Q × G

def step (r : R) (x : Label Q G) : Label Q G := (A.next r x.1,x.2*A.shift r x.1)

theorem step_back (r : R) (x : Label Q G) : A.step r (A.step r x) = x := by
  rcases x with ⟨q,f⟩
  simp [step,A.reverseState,mul_assoc,A.reverseFrame]

def Adj (x y : Label Q G) := ∃ r, A.step r x = y
abbrev Walk (x y : Label Q G) := Relation.ReflTransGen A.Adj x y

theorem walk_back {x y : Label Q G} (p : A.Walk x y) : A.Walk y x :=
  Relation.ReflTransGen.symmetric (fun _ _ ⟨r,e⟩ => ⟨r,e ▸ A.step_back r _⟩) p

def left (t : G) (x : Label Q G) : Label Q G := (x.1,t*x.2)

@[simp] theorem left_one (x : Label Q G) : left (1 : G) x = x := by
  cases x; simp [left]

@[simp] theorem left_mul (a b : G) (x : Label Q G) : left (a*b) x = left a (left b x) := by
  cases x; simp [left,mul_assoc]

theorem step_left (t : G) (r : R) (x : Label Q G) :
    A.step r (left t x) = left t (A.step r x) := by simp [step,left,mul_assoc]

theorem walk_left (t : G) {x y : Label Q G} (p : A.Walk x y) :
    A.Walk (left t x) (left t y) := by
  induction p with
  | refl => exact .refl
  | tail h e ih =>
    obtain ⟨r,rfl⟩ := e
    exact ih.tail ⟨r,A.step_left t r _⟩

def reachable (q : Q) : Set (Label Q G) := {x | A.Walk (q,1) x}
abbrev Lift (q : Q) := ↥(A.reachable q)

/-- Return frames of closed state walks form a subgroup. A closed state walk
may have nonidentity placement. -/
def returns (q : Q) : Subgroup G where
  carrier := {f | A.Walk (q,1) (q,f)}
  one_mem' := .refl
  mul_mem' := by
    intro a b ha hb
    have shifted := A.walk_left a hb
    exact ha.trans (by simpa [left] using shifted)
  inv_mem' := by
    intro a ha
    have shifted := A.walk_left a⁻¹ (A.walk_back ha)
    simpa [left] using shifted

theorem reachable_left (q : Q) (h : A.returns q) {x : Label Q G} (hx : x ∈ A.reachable q) :
    left h.val x ∈ A.reachable q := by
  have start : A.Walk (q,1) (q,h.val) := h.property
  exact start.trans (by simpa [left] using A.walk_left h.val hx)

def reindex (q : Q) (h : A.returns q) : Equiv.Perm (A.Lift q) where
  toFun x := ⟨left h.val x.val,A.reachable_left q h x.property⟩
  invFun x := ⟨left (h⁻¹ : A.returns q).val x.val,A.reachable_left q h⁻¹ x.property⟩
  left_inv x := Subtype.ext (by simp [left])
  right_inv x := Subtype.ext (by simp [left])

@[simp] theorem reindex_state (q : Q) (h : A.returns q) (x : A.Lift q) :
    (A.reindex q h x).val.1 = x.val.1 := rfl

@[simp] theorem reindex_frame (q : Q) (h : A.returns q) (x : A.Lift q) :
    (A.reindex q h x).val.2 = h.val*x.val.2 := rfl

def returnAction (q : Q) : A.returns q →* Equiv.Perm (A.Lift q) where
  toFun := A.reindex q
  map_one' := Equiv.ext (fun x => Subtype.ext (left_one x.val))
  map_mul' h k := Equiv.ext (fun x => Subtype.ext (left_mul h.val k.val x.val))

def rank (q : Q) (r : R) (x : A.Lift q) : A.Lift q :=
  ⟨A.step r x.val,x.property.tail ⟨r,rfl⟩⟩

theorem rank_back (q : Q) (r : R) (x : A.Lift q) : A.rank q r (A.rank q r x) = x :=
  Subtype.ext (A.step_back r x.val)

def base (q : Q) : A.Lift q := ⟨(q,1),Relation.ReflTransGen.refl⟩

theorem reached_by_ranks (q : Q) (x : A.Lift q) :
    Relation.ReflTransGen (fun u v => ∃ r, A.rank q r u = v) (A.base q) x := by
  obtain ⟨x,hx⟩ := x
  change A.Walk (q,1) x at hx
  induction hx with
  | refl => exact .refl
  | tail h e ih =>
    obtain ⟨r,hr⟩ := e
    exact ih.tail ⟨r,Subtype.ext hr⟩

theorem reindex_rank (q : Q) (h : A.returns q) (r : R) (x : A.Lift q) :
    A.reindex q h (A.rank q r x) = A.rank q r (A.reindex q h x) :=
  Subtype.ext (A.step_left _ _ _).symm

/-- The unique left multiplier between two reachable frames at the same
state is a return frame at the base state. The reverse path to the base
certifies this independently of the words reaching either frame. -/
theorem same_state (q : Q) {x y : A.Lift q} (eq : x.val.1 = y.val.1) :
    ∃! h : A.returns q, A.reindex q h x = y := by
  let t := y.val.2*x.val.2⁻¹
  have atY : left t x.val = y.val := Prod.ext eq (by simp [left,t,mul_assoc])
  have back := A.walk_left t (A.walk_back x.property)
  rw [atY] at back
  have ht : t ∈ A.returns q := y.property.trans (by simpa [left] using back)
  refine ⟨⟨t,ht⟩,Subtype.ext atY,?_⟩
  intro k hk
  apply Subtype.ext
  have frame : k.val*x.val.2 = y.val.2 :=
    congrArg (fun z : A.Lift q => z.val.2) hk
  exact (eq_mul_inv_iff_mul_eq).mpr frame

theorem same_state_iff (q : Q) (x y : A.Lift q) :
    x.val.1 = y.val.1 ↔ ∃ h : A.returns q, A.reindex q h x = y :=
  ⟨fun eq => (A.same_state q eq).exists, fun ⟨h,eq⟩ => calc
    x.val.1 = (A.reindex q h x).val.1 := rfl
    _ = y.val.1 := congrArg (fun z : A.Lift q => z.val.1) eq⟩

/-- Choose one reachable frame per reachable state. The resulting finite
set meets every return-frame orbit; unreachable states need no witness. -/
theorem finiteRepresentatives [Finite Q] (q : Q) :
    ∃ K : Set (A.Lift q), K.Finite ∧ ∀ x : A.Lift q,
      ∃ y ∈ K, ∃ h : A.returns q, A.reindex q h y = x := by
  classical
  let state := fun x : A.Lift q => x.val.1
  let pick (p : Set.range state) : A.Lift q := p.property.choose
  refine ⟨range pick,Set.finite_range _,?_⟩
  intro x
  let p : Set.range state := ⟨state x,mem_range_self x⟩
  have eq : (pick p).val.1 = x.val.1 := p.property.choose_spec
  exact ⟨pick p,mem_range_self p,(A.same_state q eq).exists⟩

#print axioms same_state
#print axioms reindex_rank
#print axioms finiteRepresentatives
end System
end Census.EndpointContinuation
