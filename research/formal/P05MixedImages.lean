import P05MixedOrbit

namespace Census.MixedOrbit
set_option maxRecDepth 12000
set_option maxHeartbeats 0
open EndpointTransport EndpointPartition TrivialMask

/-- The pointwise mask transport follows from the original chart action on an
accepted selector. This specialization reuses push_marks and its inverse chart
identities without importing finite-cardinality results. -/
theorem generator_images (b m : Nat) (actual : m ∈ rawMasks p0_5) :
    ∃ v ∈ rawMasks p0_5, ∀ i<528, v.testBit (step b i)=m.testBit i := by
  have compatible : WideCompatible p0_5 p0_5 (generator b) 10 := by
    unfold generator
    split
    · exact P05Relabel.compatible1
    · exact P05Relabel.compatible2
  obtain ⟨ids,member,rfl⟩ := List.mem_map.mp actual
  have valid := (List.mem_filter.mp member).2
  cases he : assembled p0_5 ids with
  | none => simp [Census.valid,he] at valid
  | some e =>
    obtain ⟨out,ho,perm,_,_,_⟩ := compatible.push_marks member he TrivialChain.p0_5.cleanOptions
      TrivialChain.p0_5.cleanOptions good_p0_5.toLayout
    refine ⟨mask out,List.mem_map.mpr ⟨out,ho,rfl⟩,?_⟩
    intro i hi
    simp only [bit_mask,decide_eq_decide]
    constructor
    · intro present
      obtain ⟨k,hk,mapEq⟩ := List.mem_map.mp (perm.mem_iff.mpr present)
      have id := congrArg (optionSlot 10 (generator b).inverseOptions) mapEq
      change optionSlot 10 _ ((generator b).optionAt 10 k) =
        optionSlot 10 _ ((generator b).optionAt 10 i) at id
      rw [(compatible.charts k ((of_assembly p0_5 ids e he).bounds _ hk)).leftInv,
        (compatible.charts i hi).leftInv] at id
      exact id ▸ hk
    · intro present
      exact perm.mem_iff.mp (List.mem_map.mpr ⟨i,present,rfl⟩)

/-- Numeric specialization of the same chart map; division by a power of
two avoids the high kernel cost of repeated natural right shifts. -/
def quickStep (b i : Nat) := (generator b).options / 2^(10*i) % 1024

theorem quickStep_eq (b i : Nat) : quickStep b i=step b i := by
  simp only [quickStep,step,Code.optionAt,optionSlot,Nat.shiftRight_eq_div_pow]

def quickClosed (keys : Nat → List Nat) (n : Nat) (pre : Nat → Nat → Nat) (b j : Nat) :=
  let k := pre b j
  decide (k<n) && (keys k).all (fun i => decide (i<528)) &&
    (mask ((keys k).map (quickStep b)) == mask (keys j))

theorem quickClosed_eq (keys n pre b j) : quickClosed keys n pre b j=closedAt keys n pre b j := by
  simp only [quickClosed,closedAt,show quickStep b=step b from funext (quickStep_eq b)]

def quickMove : List Nat → Nat → Nat
  | [], i => i
  | b::rest,i => quickMove rest (quickStep b i)

theorem quickMove_eq (w : List Nat) (i : Nat) : quickMove w i=move w i := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih => simp only [quickMove,move,ih,quickStep_eq]

def quickCut (A B : List Nat) (raw : Nat) (h : Cut) := decide (
  raw=FiberComplement.negative (cutKeys h) ∧ h.a∈A ∧ quickMove h.word h.q ∈ A ∧ h.q<528 ∧
    (if h.second then h.a=quickMove h.word h.q ∧ h.c∈B ∧ quickMove h.word h.t∈B ∧ h.t<528 ∧ h.c<quickMove h.word h.t
     else h.a<quickMove h.word h.q))

theorem quickCut_eq (A B raw h) : quickCut A B raw h=cutOK A B raw h := by
  simp only [quickCut,cutOK,quickMove_eq]

#print axioms generator_images
end Census.MixedOrbit
