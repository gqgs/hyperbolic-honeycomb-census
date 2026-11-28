import Std

/-! Parallel routing of the original archive columns. At any occupied output
position, the arbitrary number of data bitplanes all read one common input. -/
namespace Census.ArchiveProjection.Routing

structure Layer where
  distance : Nat
  low : Nat
  high : Nat
  stay : Nat

def Layer.apply (L : Layer) (x : Nat) : Nat :=
  ((x >>> L.distance) &&& L.low) ||| ((x <<< L.distance) &&& L.high) ||| (x &&& L.stay)

def Layer.ok (L : Layer) : Bool :=
  ((L.low &&& L.high)==0) && ((L.low &&& L.stay)==0) && ((L.high &&& L.stay)==0)

theorem Layer.read {L : Layer} (legal : L.ok=true) {mask j : Nat}
    (hit : (L.apply mask).testBit j=true) :
    ∃ k, mask.testBit k=true ∧ ∀ x, (L.apply x).testBit j=x.testBit k := by
  obtain ⟨⟨lh,ls⟩,hs⟩ := (by simpa only [Layer.ok,Bool.and_eq_true,beq_iff_eq] using legal :
    (L.low &&& L.high=0 ∧ L.low &&& L.stay=0) ∧ L.high &&& L.stay=0)
  have a := congrArg (fun z : Nat => z.testBit j) lh
  have b := congrArg (fun z : Nat => z.testBit j) ls
  have c := congrArg (fun z : Nat => z.testBit j) hs
  simp only [Nat.testBit_and,Nat.zero_testBit] at a b c
  cases low : L.low.testBit j <;> cases high : L.high.testBit j <;> cases stay : L.stay.testBit j <;>
    simp_all only [Layer.apply,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft,Bool.and_false,Bool.and_true,Bool.false_and,Bool.true_and,
      Bool.false_or,Bool.or_false,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true]
  · exact ⟨j,hit,fun _ => rfl⟩
  · obtain ⟨bound,h⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨j-L.distance,h,fun x => by simp [bound]⟩
  · exact ⟨L.distance+j,hit,fun _ => rfl⟩

def run (layers : List Layer) (x : Nat) : Nat := layers.foldl (fun v L => L.apply v) x

theorem read {layers : List Layer} (legal : layers.all Layer.ok=true) {mask j : Nat}
    (hit : (run layers mask).testBit j=true) :
    ∃ k, mask.testBit k=true ∧ ∀ x, (run layers x).testBit j=x.testBit k := by
  induction layers generalizing mask j with
  | nil => exact ⟨j,hit,fun _ => rfl⟩
  | cons L rest ih =>
    obtain ⟨ok,law⟩ := Bool.and_eq_true_iff.mp legal
    obtain ⟨t,ht,eq⟩ := ih law (mask:=L.apply mask) hit
    obtain ⟨k,hk,eq'⟩ := L.read ok ht
    exact ⟨k,hk,fun x => (eq (L.apply x)).trans (eq' x)⟩

/-- Transport all marked source columns and the footprint through one shared
routing network. The lemma gives the same original input for every option. -/
theorem columns {layers : List Layer} {c : Nat → Nat} {perm : Nat → Nat} {n before after : Nat}
    (legal : layers.all Layer.ok=true) (moved : run layers before=after)
    (pull : ∀ i<n, run layers (c i)=c (perm i)) (j : Nat) (hit : after.testBit j=true) :
    ∃ k, before.testBit k=true ∧ ∀ i<n, (c (perm i)).testBit j=(c i).testBit k := by
  obtain ⟨k,hk,h⟩ := read legal (moved ▸ hit : (run layers before).testBit j=true)
  exact ⟨k,hk,fun i hi => (congrArg (fun v : Nat => v.testBit j) (pull i hi)).symm.trans (h _)⟩

#print axioms columns
end Census.ArchiveProjection.Routing
