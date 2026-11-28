import EndpointGeometricCongruence

/-! Ambient equivalent developed flag systems have identical sets of
root observations after any common finite number of four-rank refinements.
The converse is unnecessary for proving a lower bound. -/
namespace Census.ArchiveColor
open Geometry EndpointRegister EndpointLanguage RegisterGauge RegisterMarks UniversalCell UniversalSite
variable {I : Type*} {p : I → Problem} {e : I → Nat} (a : ∀ i, Accepted (p i) (e i))

abbrev Color (p : I → Problem) := ∀ i, Fin (p i).n → Nat

def compatible (c : Color p) : Prop := ∀ i j x y, Same (a i) (a j) x y → c i x=c j y

def observed : Color p := fun _ q => (stateType q).val

theorem observed_ok : compatible a observed :=
  fun _ _ _ _ h => congrArg Fin.val (h [])

def next (mix : Nat → (Fin 4 → Nat) → Nat) (c : Color p) : Color p :=
  fun i q => mix (c i q) (fun r => c i ((a i).rank r q))

theorem next_ok {c : Color p} (h : compatible a c) (mix) : compatible a (next a mix c) := by
  intro i j x y same
  unfold next
  rw [h i j x y same]
  congr 1
  funext r
  apply h
  exact fun w => same (r::w)

def iterate (mix : Nat → Nat → (Fin 4 → Nat) → Nat) : Nat → Color p
  | 0 => observed
  | k+1 => next a (mix k) (iterate mix k)

theorem iterate_ok (mix) (n) : compatible a (iterate a mix n) := by
  induction n with
  | zero => exact observed_ok a
  | succ n ih => exact next_ok a ih _

variable (hp : ∀ i, p i∈suppliedTables) (base : ∀ i, Fin (p i).n)
  (dev : ∀ i, Develops (hp i) (a i) (base i))
  (elig : ∀ i, Eligible (family (hp i) (a i) (base i)))

def tiling (i : I) : Tiling := ⟨_,elig i⟩

include dev in
theorem ranges_eq {c : Color p} (ok : compatible a c) {i j : I}
    (same : ambient.r (tiling a hp base elig i) (tiling a hp base elig j)) :
    Set.range (c i)=Set.range (c j) := by
  have incl (u v : I) (rel : ambient.r (tiling a hp base elig u) (tiling a hp base elig v)) :
      Set.range (c u) ⊆ Set.range (c v) := by
    have eq := (ambient_iff_compare (hp u) _ (hp v) _
      (dev u) (elig u) (dev v) (elig v)).mp rel
    have roots := (compareRoots_iff _ _ (hp u) (base u)).mp eq
    rintro _ ⟨q,rfl⟩
    obtain ⟨x,h⟩ := (fixed_root _ _ (hp u) q).mp roots
    exact ⟨x,(ok u v q x h).symm⟩
  exact Set.Subset.antisymm (incl i j same) (incl j i (ambient.symm same))

include dev in
theorem minima_eq {c : Color p} (ok : compatible a c) {i j : I} {ki kj : Nat}
    (hi : IsLeast (Set.range (c i)) ki) (hj : IsLeast (Set.range (c j)) kj)
    (same : ambient.r (tiling a hp base elig i) (tiling a hp base elig j)) : ki=kj := by
  rw [ranges_eq a hp base dev elig ok same] at hi
  exact hi.unique hj

#print axioms iterate_ok
#print axioms minima_eq
end Census.ArchiveColor
