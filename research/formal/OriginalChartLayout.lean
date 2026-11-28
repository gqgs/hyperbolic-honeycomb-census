import trivial_search_rules
import TrivialMaskLayout
import Tables

namespace Census.Geometry.Recovery.SelectorRecovery
open EndpointPartition

/-- An original chart is determined by one active source/target lane. The
inverse dictionary uses a fixed rank-1 step after the target. -/
structure TableLaws (p : Problem) : Prop where
  layout : Layout p
  clean : PositiveSearch.clean p=true
  bounded : ∀ i < p.options.size, ∀ x, active p x i=true → x<p.n
  index : ∃ decode, TrivialChain.Represents p decode

def domainBound (p : Problem) := p.options.all (fun a => decide (a.domain < 2^p.n))

theorem bounded_of (p : Problem) (h : domainBound p=true) : ∀ i < p.options.size, ∀ x, active p x i=true → x<p.n := by
  intro i hi x bit
  have cap : p.options[i].domain < 2^p.n := of_decide_eq_true (Array.all_eq_true.mp h i hi)
  apply Nat.lt_of_not_ge
  intro bad
  have lo := Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) bad)
  have off := Nat.testBit_lt_two_pow lo
  simp only [active,Array.getElem?_eq_getElem hi,Option.getD_some,off] at bit
  cases bit
end Census.Geometry.Recovery.SelectorRecovery
