import ArchiveAnchorSound
import ArchiveAnchorArithmetic

/-! Semantics of the compact packet. The adapter requests only a finite
enumeration of the physical roots of one local type, the observed destination
type at each probe, and the reached root after the prescribed return word.
It never assumes that the minimized keys agree under congruence. -/
namespace Census.ArchiveAnchorBridge
open Geometry EndpointRegister RegisterGauge UniversalCell UniversalSite RegisterMarks ArchiveColor
open ArchiveAnchorArithmetic
variable {I : Type*} {p : I → Problem} {e : I → Nat} (a : ∀ i, Accepted (p i) (e i))
  (t : Color p) (probe : Nat → List (Fin 4)) (back : Nat → List (Fin 4)) (k : Nat)

def seedMix (k : Nat) (_ : Nat) (z : Nat → Nat × Nat) :=
  horner 65599 0 ((List.range k).map fun j => (z j).1)
def laterMix (k b : Nat) (s : Nat) (z : Nat → Nat × Nat) :=
  horner b s ((List.range k).map fun j => (z j).2)
def seed := anchorRound a t (fun _ _ => 0) probe back (seedMix k)
def update (b : Nat) (c : Color p) := anchorRound a t c probe back (laterMix k b)
def observedFourth : Color p :=
  update a t probe back k 1099511628211 (update a t probe back k 16777619
    (update a t probe back k 1000003 (seed a t probe back k)))

theorem compatible_fourth (ht : compatible a t) : compatible a (observedFourth a t probe back k) := by
  apply anchorRound_ok a ht
  apply anchorRound_ok a ht
  apply anchorRound_ok a ht
  apply anchorRound_ok a ht
  exact fun _ _ _ _ _ => rfl

structure Coordinates (i : I) (tag d : Nat) (row : Row) where
  root : Nat → Fin (p i).n
  roots : ∀ x, t i x=tag ↔ ∃ h<d, root h=x
  observation : ∀ u<d, ∀ j<k,
    t i (run (a i).rank (root u) (probe j))=atField row.fields k u j / 8
  returns : ∀ u<d, ∀ j<k,
    let y := run (a i).rank (root u) (probe j)
    run (a i).rank y (back (t i y)) = root (next row.fields k u j)

variable {a t probe back k} {i : I} {tag d : Nat} {r : Row}
  (C : Coordinates a t probe back k i tag d r)

private theorem seed_eq (u) (hu : u<d) : seed a t probe back k i (C.root u)=first r.fields k u := by
  apply congrArg (horner 65599 0)
  apply List.map_congr_left
  intro j hj
  exact C.observation u hu j (List.mem_range.mp hj)

private theorem step_eq {b : Nat} {c : Color p} {f : Nat → Nat}
    (inside : ∀ u<d, ∀ j<k, next r.fields k u j<d)
    (prev : ∀ u<d, c i (C.root u)=f u) (u) (hu : u<d) :
    update a t probe back k b c i (C.root u)=ArchiveAnchorArithmetic.step r.fields k b f u := by
  change horner b (c i (C.root u)) _ = horner b (f u) _
  rw [prev u hu]
  apply congrArg (horner b (f u))
  apply List.map_congr_left
  intro j hj
  change c i (run (a i).rank (run (a i).rank (C.root u) (probe j)) _) = _
  rw [C.returns u hu j (List.mem_range.mp hj)]
  exact prev _ (inside u hu j (List.mem_range.mp hj))

include C in
theorem minimum (numeric : ArchiveAnchorArithmetic.valid d k r=true) :
    IsLeast (anchorValues t (observedFourth a t probe back k) tag i) r.key := by
  have every := (Bool.and_eq_true_iff.mp numeric).1
  have inside (u) (hu : u<d) (j) (hj : j<k) : next r.fields k u j<d := by
    have h := List.all_eq_true.mp every u (List.mem_range.mpr hu)
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
    exact h.1.1.1.1.1 j hj
  have ranks (u) (hu : u<d) : observedFourth a t probe back k i (C.root u)=fourth r.fields k u :=
    step_eq C inside (step_eq C inside (step_eq C inside (seed_eq C))) u hu
  have values := minimum_sound numeric
  obtain ⟨q,hq,eq⟩ := values.1
  refine ⟨⟨C.root q,(C.roots _).mpr ⟨q,hq,rfl⟩,(ranks q hq).trans eq⟩,?_⟩
  rintro v ⟨x,localType,hv⟩
  obtain ⟨u,hu,rfl⟩ := (C.roots x).mp localType
  rw [← hv,ranks u hu]
  exact values.2 _ hu

#print axioms compatible_fourth
#print axioms minimum
end Census.ArchiveAnchorBridge
