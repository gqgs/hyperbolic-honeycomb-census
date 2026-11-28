import ArchiveColorSound

/-! A contracted step follows a common probe, reads the destination's local
type, then follows a word chosen by that type. Congruence preserves all
such observations, including minima taken only on a selected root type. -/
namespace Census.ArchiveColor
open Geometry EndpointRegister EndpointLanguage UniversalCell UniversalSite RegisterMarks
variable {I R : Type*} {p : I → Problem} {e : I → Nat} (a : ∀ i, Accepted (p i) (e i))

private theorem afterWord {i j : I} {x y} (agree : Same (a i) (a j) x y) (w : List (Fin 4)) :
    Same (a i) (a j) (run (a i).rank x w) (run (a j).rank y w) :=
  fun v => by simpa only [append] using agree (w++v)

def sampleAt (t : Color p) (c : Color p) (probe : R → List (Fin 4))
    (returnWord : Nat → List (Fin 4)) (i : I) (x : Fin (p i).n) (r : R) : Nat × Nat :=
  let y := run (a i).rank x (probe r)
  (t i y,c i (run (a i).rank y (returnWord (t i y))))

theorem sampleAt_eq {t c : Color p} (ht : compatible a t) (hc : compatible a c)
    (probe : R → List (Fin 4)) (back : Nat → List (Fin 4))
    {i j : I} {x y} (h : Same (a i) (a j) x y) (r : R) :
    sampleAt a t c probe back i x r=sampleAt a t c probe back j y r := by
  have first := afterWord a h (probe r)
  have eq := ht i j _ _ first
  apply Prod.ext
  · exact eq
  · unfold sampleAt
    dsimp only
    rw [eq]
    exact hc i j _ _ (afterWord a first _)

def anchorRound (t c : Color p) (probe : R → List (Fin 4)) (back : Nat → List (Fin 4))
    (mix : Nat → (R → Nat × Nat) → Nat) : Color p :=
  fun i x => mix (c i x) (sampleAt a t c probe back i x)

theorem anchorRound_ok {t c : Color p} (ht : compatible a t) (hc : compatible a c)
    (probe : R → List (Fin 4)) (back : Nat → List (Fin 4)) (mix) :
    compatible a (anchorRound a t c probe back mix) := by
  intro i j x y h
  unfold anchorRound
  rw [hc i j x y h]
  congr 1
  funext r
  exact sampleAt_eq a ht hc probe back h r

def anchorValues (t c : Color p) (tag : Nat) (i : I) : Set Nat :=
  {k | ∃ x, t i x=tag ∧ c i x=k}

variable (hp : ∀ i, p i∈suppliedTables) (base : ∀ i, Fin (p i).n)
  (dev : ∀ i, Develops (hp i) (a i) (base i))
  (elig : ∀ i, Eligible (family (hp i) (a i) (base i)))

include dev in
theorem anchorValues_eq {t c : Color p} (ht : compatible a t) (hc : compatible a c)
    {i j : I} (same : ambient.r (tiling a hp base elig i) (tiling a hp base elig j)) (tag : Nat) :
    anchorValues t c tag i = anchorValues t c tag j := by
  have incl (u v : I) (rel : ambient.r (tiling a hp base elig u) (tiling a hp base elig v)) :
      anchorValues t c tag u ⊆ anchorValues t c tag v := by
    have eq := (ambient_iff_compare (hp u) _ (hp v) _
      (dev u) (elig u) (dev v) (elig v)).mp rel
    have roots := (compareRoots_iff _ _ (hp u) (base u)).mp eq
    rintro k ⟨q,tagq,col⟩
    obtain ⟨x,h⟩ := (fixed_root _ _ (hp u) q).mp roots
    exact ⟨x,(ht u v q x h).symm.trans tagq,(hc u v q x h).symm.trans col⟩
  exact Set.Subset.antisymm (incl i j same) (incl j i (ambient.symm same))

include dev in
theorem anchorMinima_eq {t c : Color p} (ht : compatible a t) (hc : compatible a c)
    {i j : I} {tag ki kj : Nat}
    (hi : IsLeast (anchorValues t c tag i) ki) (hj : IsLeast (anchorValues t c tag j) kj)
    (same : ambient.r (tiling a hp base elig i) (tiling a hp base elig j)) : ki=kj := by
  rw [anchorValues_eq a hp base dev elig ht hc same tag] at hi
  exact hi.unique hj

#print axioms anchorRound_ok
#print axioms anchorMinima_eq
end Census.ArchiveColor
