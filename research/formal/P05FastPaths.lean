import P05FastGeometry
import P05C3Words

namespace Census.P05FastPaths
open TrivialMask TrivialChain.p0_5 TrivialCompact
set_option Elab.async false
open P05C3Rup
def quick (w : Nat → Nat) (raw keys : Nat → List Nat) (n : Nat) (hint : Nat → Nat) (i : Nat) :=
  if hint i % 8 = 2 then mask (raw i) == w i && horn (raw i) (hint i/8)
  else Word.init w raw keys n hint i

theorem quick_eq (w raw keys n hint i) : quick w raw keys n hint i = Word.init w raw keys n hint i := by
  by_cases h : hint i%8=2
  · simp only [quick,horn_eq,Word.init,checkedSource,Word.source,h,inputOK,geometry,check,if_true]
  · simp only [quick,if_neg h]
#print axioms quick_eq
end Census.P05FastPaths
