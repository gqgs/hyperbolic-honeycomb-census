import P05Chart2Bounds
import P05RelabelG1

namespace Census.P05Chart2
open TrivialMask EndpointTransport P05Relabel
attribute [local irreducible] fullSolutions
set_option Elab.async false
set_option maxRecDepth 10000

private theorem step {c : Code} (h : WideCompatible p0_5 p0_5 c 10) (a b : List Nat)
    (bound : a.all (fun i => decide (i<p0_5.options.size))=true)
    (takes : a.map (c.optionAt 10)=b) :
    count p0_5 (mask a) ≤ count p0_5 (mask b) := by
  rw [←takes]
  exact h.seed_count_le TrivialChain.p0_5.cleanOptions TrivialChain.p0_5.cleanOptions
    good_p0_5 good_p0_5 a (fun i hi => of_decide_eq_true (List.all_eq_true.mp bound i hi))

private theorem same {c : Code} (h : WideCompatible p0_5 p0_5 c 10) (a b : List Nat)
    (boundA : a.all (fun i => decide (i<p0_5.options.size))=true)
    (boundB : b.all (fun i => decide (i<p0_5.options.size))=true)
    (toB : a.map (c.optionAt 10)=b) (toA : b.map (c.optionAt 10)=a) :
    count p0_5 (mask a) = count p0_5 (mask b) :=
  Nat.le_antisymm (step h a b boundA toB) (step h b a boundB toA)

theorem zero5 : count p0_5 (mask [5,95])=0 :=
  (same compatible1 [5,95] [2,49] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans P05UpperRows.P05Cube2x49.excluded

theorem zero348 : count p0_5 (mask [348,389])=0 :=
  (same compatible2 [348,389] [5,95] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans zero5

theorem sixteen5 : count p0_5 (mask [5,51,377,373])=16 :=
  (same compatible1 [5,51,377,373] [2,51,355,385] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans subcube16

theorem sixteen2b : count p0_5 (mask [2,52,355,385])=16 :=
  (same compatible2 [2,52,355,385] [2,51,355,385] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans subcube16

theorem sixteen348 : count p0_5 (mask [348,52,525,363])=16 :=
  (same compatible2 [348,52,525,363] [5,51,377,373] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans sixteen5

theorem sixteen5b : count p0_5 (mask [5,97,377,373])=16 :=
  (same compatible1 [5,97,377,373] [2,52,355,385] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans sixteen2b

theorem sixteen348b : count p0_5 (mask [348,97,525,363])=16 :=
  (same compatible2 [348,97,525,363] [5,97,377,373] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).trans sixteen5b

#print axioms sixteen348b
end Census.P05Chart2
