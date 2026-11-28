import Mathlib.Logic.Equiv.Defs
namespace Census

/-- Metric tags observed after a word in the four flag involutions. -/
structure Observer (S T : Type*) where
  tag : S → T
  move : Fin 4 → S → S

namespace Observer
variable {S T A B : Type*}
def walk (M : Observer S T) (x : S) : List (Fin 4) → S
  | [] => x
  | i::w => walk M (M.move i x) w

def language (M : Observer S T) (x : S) (w : List (Fin 4)) := M.tag (M.walk x w)

theorem respects {M : Observer A T} {N : Observer B T} (f : A → B)
    (label : ∀ a, M.tag a = N.tag (f a))
    (step : ∀ i a, f (M.move i a) = N.move i (f a)) (a : A) (w : List (Fin 4)) :
    M.language a w = N.language (f a) w := by
  induction w generalizing a with
  | nil => exact label a
  | cons i w ih => exact (ih (M.move i a)).trans (congrArg (fun b => N.language b w) (step i a))

/-- Quotient by indistinguishability of all finite rank-word observations. -/
def indist (M : Observer S T) : Setoid S where
  r a b := M.language a = M.language b
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

def reducedTag (M : Observer S T) : Quotient M.indist → T :=
  Quotient.lift M.tag (fun a b h => congrFun (show M.language a = M.language b from h) [])

def reducedMove (M : Observer S T) (i : Fin 4) :
    Quotient M.indist → Quotient M.indist :=
  Quotient.map' (M.move i) (by
    intro a b h; apply funext; intro w
    exact congrFun (show M.language a = M.language b from h) (i::w))

/-- A surjective change of marking preserving observations and transitions
induces a bijection of language quotients. It may collapse physical states. -/
noncomputable def remarking {M : Observer A T} {N : Observer B T} (f : A → B)
    (onto : Function.Surjective f) (tag : ∀ a, M.tag a = N.tag (f a))
    (step : ∀ i a, f (M.move i a) = N.move i (f a)) :
    Quotient M.indist ≃ Quotient N.indist := by
  have same (a : A) : M.language a = N.language (f a) := funext (respects f tag step a)
  have iff (a b : A) : M.indist.r a b ↔ N.indist.r (f a) (f b) := by
    change M.language a = M.language b ↔ N.language (f a) = N.language (f b)
    rw [same,same]
  let q : Quotient M.indist → Quotient N.indist := Quotient.map' f (fun {a b} => (iff a b).mp)
  apply Equiv.ofBijective q
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        intro h
        exact Quotient.sound ((iff a b).mpr (@Quotient.exact _ N.indist _ _ h))
  · intro b
    induction b using Quotient.inductionOn with | _ b =>
      obtain ⟨a,rfl⟩ := onto b
      exact ⟨Quotient.mk _ a,rfl⟩
#print axioms remarking
end Observer
end Census
