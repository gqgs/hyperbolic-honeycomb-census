import GeometricFacetRank
import UniversalPhysicalFlags

/-! A prototype flag records its root and its ordered three neighbors.
The three internal rank changes are integer operations on these rows. -/
namespace Census.Geometry.Recovery.Machine
open Set Edge

structure Row where
  root : Z3
  first : Z3
  second : Z3
  third : Z3
deriving DecidableEq, Inhabited, BEq

def ray (b : Row) : Fin 3 → Z3 := Fin.cases b.first (Fin.cases b.second (fun _ => b.third))
def valid (k : Kind) (b : Row) := b.root ∈ sites k ∧ (∀ i : Fin 3, ray b i ∈ around k b.root) ∧
  (∀ i j : Fin 3, ray b i = ray b j → i=j)
instance (k : Kind) (b : Row) : Decidable (valid k b) := by unfold valid; infer_instance

def rows (k : Kind) : List Row := (sites k).flatMap fun x =>
  let n := around k x
  n.flatMap fun a => n.flatMap fun b => (n.map fun c => Row.mk x a b c).filter (fun r => decide (valid k r))

theorem mem_rows {k : Kind} {w : Row} : w∈rows k ↔ valid k w := by
  constructor
  · simp only [rows,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
    rintro ⟨_,_,_,_,_,_,_,h⟩
    exact h
  · rcases w with ⟨x,a,b,c⟩
    intro v
    simp only [rows,List.mem_flatMap,List.mem_filter,List.mem_map,decide_eq_true_eq]
    exact ⟨x,v.1,a,v.2.1 0,b,v.2.1 1,⟨c,v.2.1 2,rfl⟩,v⟩

def flip0 (k : Kind) (w : Row) : Row :=
  ⟨w.first,w.root,result k w.root w.first w.second,result k w.root w.first w.third⟩
def flip1 (w : Row) : Row := ⟨w.root,w.second,w.first,w.third⟩
def flip2 (w : Row) : Row := ⟨w.root,w.first,w.third,w.second⟩
def inner (k : Kind) (r : Fin 3) (w : Row) : Row := Fin.cases (flip0 k w) (Fin.cases (flip1 w) (fun _ => flip2 w)) r
def rawWalk (k : Kind) (w : Row) (word : List (Fin 3)) := word.foldl (fun b r => inner k r b) w

def code (k : Kind) (w : Row) (i j : Fin 3) := 81 * (Edge.cosine k (ray w i) (ray w j))^2
def tag (k : Kind) (w : Row) : Fin 7 :=
  ((List.finRange 7).find? (fun t => decide (∀ i j : Fin 3, code k w i j=Census.UniversalSite.neighborCode t i j))).getD 0

def period (k : Kind) (w : Row) := RegisterGauge.orderOf (tag k w)
def spin (k : Kind) (w : Row) := flip1 (flip0 k w)
def ringTest (k : Kind) (w : Row) := decide (
  (spin k)^[period k w] w=w ∧
  (List.range (period k w)).all (fun n => decide (n=0 ∨ (spin k)^[n] w≠w))=true)

private theorem all_rows (k : Kind) : (rows k).all (fun w => decide (
    (∀ r : Fin 3, valid k (inner k r w)) ∧
    (∀ i j : Fin 3, code k w i j=Census.UniversalSite.neighborCode (tag k w) i j) ∧
    tag k (flip0 k w) = tag k w ∧ ringTest k w = true)) = true := by cases k <;> decide +kernel

theorem inner_valid {k w} (v : valid k w) (r : Fin 3) : valid k (inner k r w) :=
  (of_decide_eq_true (List.all_eq_true.mp (all_rows k) w (mem_rows.mpr v))).1 r
theorem tag_exact {k w} (v : valid k w) (i j : Fin 3) :
    code k w i j=Census.UniversalSite.neighborCode (tag k w) i j :=
  (of_decide_eq_true (List.all_eq_true.mp (all_rows k) w (mem_rows.mpr v))).2.1 i j
theorem tag_reflect {k w} (v : valid k w) : tag k (flip0 k w)=tag k w :=
  (of_decide_eq_true (List.all_eq_true.mp (all_rows k) w (mem_rows.mpr v))).2.2.1
theorem ring_exact {k w} (v : valid k w) :
    (spin k)^[period k w] w=w ∧ ∀ n, 0<n → n<period k w → (spin k)^[n] w ≠ w := by
  have h := of_decide_eq_true ((of_decide_eq_true (List.all_eq_true.mp (all_rows k) w (mem_rows.mpr v))).2.2.2)
  exact ⟨h.1,fun n pos small => (of_decide_eq_true (List.all_eq_true.mp h.2 n (List.mem_range.mpr small))).resolve_left pos.ne'⟩

#print axioms ring_exact
end Census.Geometry.Recovery.Machine
