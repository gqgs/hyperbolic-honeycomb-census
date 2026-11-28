import GeometricFlagRanks
import ChamberNearestKlein

/-! Exact continuation around each regular face of the three permitted
model solids. Distance comparisons identify the continuation independently
of the model's coordinates or choice of isometry. -/
namespace Census.Geometry.Recovery.Edge
open Set

def cosine (k : Kind) (a b : Z3) := (zDen k ^ 2 - 7 * ip a b) / gap k a
private theorem cosineChecks (k : Kind) : (sites k).all (fun a =>
    (sites k).all fun b => decide (numerator k a b = (cosine k a b)^2 * (gap k a * gap k b))) =
    true := by cases k <;> decide +kernel

theorem square (k : Kind) {a b : Z3} (ha : a∈sites k) (hb : b∈sites k) :
    coshSq (placedSite k a ha) (placedSite k b hb) = (cosine k a b : ℝ)^2 := by
  rw [siteDistance,div_eq_iff (ne_of_gt (mul_pos (by exact_mod_cast positiveGap k ha)
    (by exact_mod_cast positiveGap k hb)))]
  exact_mod_cast of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (cosineChecks k) a ha) b hb)

def parallelStep (a b c : Z3) (m : Int) : Z3 :=
  (c.1+m*(b.1-a.1),c.2.1+m*(b.2.1-a.2.1),c.2.2+m*(b.2.2-a.2.2))
def result (k : Kind) (a b c : Z3) := parallelStep a b c ((cosine k b c-8)/7)
private def diff (a b : Z3) : Z3 := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
private def cross (u v : Z3) : Z3 :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def normal (a b c : Z3) : Z3 :=
  let n := cross (diff b a) (diff c a)
  if ip n a < 0 then (-n.1,-n.2.1,-n.2.2) else n

def table (u v : Int) : Bool := decide ((u=64 ∧ v=1) ∨ (u=225 ∧ v=64) ∨ (u=484 ∧ v=841))
def test (k : Kind) (a b c d : Z3) : Bool :=
  (cosine k a d)^2 == (cosine k b c)^2 && table ((cosine k b c)^2) ((cosine k c d)^2)
def around (k : Kind) (a : Z3) := (sites k).filter (edge k a)

def localCheck (k : Kind) (a b c : Z3) : Bool :=
  let d := result k a b c
  let n := normal a b c
  let t := ip n a
  decide (d ∈ around k b ∧ d ≠ a ∧ test k a b c d=true ∧
    (around k b).all (fun y => decide (y ≠ a → test k a b c y=true → y=d))=true ∧
    0 < t ∧ 7*t^2 < (zDen k)^2*ip n n ∧ ip n b=t ∧ ip n c=t ∧ ip n d=t ∧
    (sites k).all (fun z => decide (ip n z ≤ t)) = true ∧
    ((sites k).any fun z => decide (ip n z < t)) = true)

theorem prototypeChecks (k : Kind) : (sites k).all (fun a =>
    (around k a).all (fun b => (around k a).all fun c => b==c || localCheck k a b c))=true := by
  cases k <;> decide +kernel

theorem checked {k : Kind} {a b c : Z3} (ha : a∈sites k) (hb : b∈around k a)
    (hc : c∈around k a) (hne : b≠c) : localCheck k a b c=true := by
  have chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (prototypeChecks k) a ha) b hb) c hc
  simpa only [beq_eq_false_iff_ne.mpr hne,Bool.false_or] using chk

#print axioms prototypeChecks
end Census.Geometry.Recovery.Edge
