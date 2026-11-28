import OneCapData
import ResidueFanMatrix

/-! Both accepted p0_0 state systems carry relative isometries of the Klein
ball. Products act on homogeneous columns and rank changes multiply a placed
frame on the right (the next prototype is mapped into the current frame).
All identities asserted of frames below are equalities of actual motions. -/
namespace Census.OneCap
open Geometry Projective SiteSolids EndpointContinuation
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem accepted (e : Fin 2) : EndpointRegister.Accepted p0_0 (endpoint e) := by
  constructor
  · decide +kernel
  · fin_cases e <;> decide +kernel

private theorem rankRows (e : Fin 2) : ∀ (q : Fin 56) (r : Fin 4),
    slot (EndpointRegister.word p0_0 (endpoint e) r) q.val = (next e q r).val := by
  fin_cases e <;> decide +kernel

theorem next_registered (e : Fin 2) (q : Fin 56) (r : Fin 4) :
    (accepted e).rank r q = next e q r := Fin.ext (rankRows e q r)

private theorem poolGram : ∀ (i : Fin 14) (j k : Fin 4),
    gram (forward i) j k = if j=k then simFactor i * weight j else 0 := by decide +kernel
private theorem poolPositive : ∀ i : Fin 14, 0 < simFactor i ∧ 0 < forward i 3 3 ∧
    prodFactor i ≠ 0 := by decide +kernel
private theorem poolProd : ∀ (i : Fin 14) (j k : Fin 4),
    prod (forward (rev i)) (forward i) j k = (if j=k then prodFactor i else 0) ∧
    prod (forward i) (forward (rev i)) j k = (if j=k then prodFactor i else 0) := by decide +kernel

theorem sim (i : Fin 14) : Sim (forward i) (simFactor i) :=
  ⟨(poolPositive i).1,poolGram i,(poolPositive i).2.1⟩

theorem validPlacement (i : Fin 14) : (placement i).Valid :=
  ⟨sim i,sim (rev i),(poolPositive i).2.2,fun j k => (poolProd i j k).1,fun j k => (poolProd i j k).2⟩

private theorem reversal (e : Fin 2) : ∀ q r,
    rev (index e q r) = index e (next e q r) r := by fin_cases e <;> decide +kernel

/-- A group of actual permutations of the open Klein ball. -/
def frames : Subgroup (Equiv.Perm Point) where
  carrier := {g | ∀ x y, coshSq (g x) (g y) = coshSq x y}
  one_mem' := fun _ _ => rfl
  mul_mem' a b x y := (a _ _).trans (b x y)
  inv_mem' := by
    intro g h x y
    simpa using (h (g.symm x) (g.symm y)).symm

abbrev Frame := ↥frames
noncomputable def mapFrame (i : Fin 14) : Frame :=
  ⟨((placement i).motion (validPlacement i)).toEquiv,((placement i).motion (validPlacement i)).metric⟩

theorem inverseFrame (i : Fin 14) : mapFrame (rev i) = (mapFrame i)⁻¹ := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rfl

noncomputable def system (e : Fin 2) : System (Fin 56) (Fin 4) Frame where
  next := fun r q => next e q r
  shift := fun r q => mapFrame (index e q r)
  reverseState r q := by
    rw [← next_registered,← next_registered]
    exact (accepted e).rank_back r q
  reverseFrame r q := by rw [← reversal e q r,inverseFrame,mul_inv_cancel]

theorem shift_lifts (e : Fin 2) (q : Fin 56) (r : Fin 4) :
    ResidueFan.Lifts (shiftMat e q r) ((system e).shift r q).val :=
  ResidueFan.lifts_act (sim (index e q r)) (fun _ => rfl)

#print axioms next_registered
#print axioms system
#print axioms shift_lifts
end Census.OneCap
