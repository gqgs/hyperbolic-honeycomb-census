import EndpointTransport

namespace Census.EndpointTransport
open EndpointPartition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def layoutOK (p : Problem) (flags : Nat) : Bool :=
  ((List.range p.rows.length).all fun j =>
    let x := slot flags j
    decide (x < p.n) && (List.range p.options.size).all
      (fun i => p.rows[j]!.contains i == active p x i)) &&
  (List.range p.options.size).all (fun i => p.rows.any (fun r => r.contains i))

theorem layout_of (p : Problem) (flags : Nat) (ok : layoutOK p flags = true) : Layout p := by
  obtain ⟨r,u⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro row hr
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hr
    have info := List.all_eq_true.mp r j (List.mem_range.mpr hj)
    obtain ⟨bx,vals⟩ := Bool.and_eq_true_iff.mp info
    refine ⟨slot flags j,of_decide_eq_true bx,?_⟩
    intro i hi
    have f := beq_iff_eq.mp (List.all_eq_true.mp vals i (List.mem_range.mpr hi))
    have roweq : p.rows[j]! = row := by simpa [hj] using e
    rw [roweq] at f
    rw [← f,List.contains_iff_mem]
  · intro i hi
    obtain ⟨row,hr,inc⟩ := List.any_eq_true.mp (List.all_eq_true.mp u i (List.mem_range.mpr hi))
    exact ⟨row,hr,by simpa using inc⟩

def pointsOK (p q : Problem) (c : Code) : Bool :=
  (List.range p.n).all fun x =>
    let y := c.F x
    decide (y < q.n) && slot c.inverseStates y == x &&
    decide (slot p.s₁ x < p.n) && decide (slot p.s₂ x < p.n) && decide (slot p.s₃ x < p.n) &&
    slot q.s₁ y == c.F (slot p.s₁ x) && slot q.s₂ y == c.F (slot p.s₂ x) &&
    slot q.s₃ y == c.F (slot p.s₃ x) && slot q.tags y == slot p.tags x &&
    slot q.orders y == slot p.orders x

def chartsOK (p q : Problem) (c : Code) (i : Nat) : Bool :=
  let j := c.O i
  decide (j < q.options.size) && slot c.inverseOptions j == i &&
  decide ((side q j).domain < 2^q.n) &&
  (List.range p.n).all (fun x =>
    (active q (c.F x) j == active p x i) &&
      (!active p x i || slot (side q j).value (c.F x) == c.F (slot (side p i).value x)))

def chartRange (p q : Problem) (c : Code) (start count : Nat) : Bool :=
  (List.range' start count).all (chartsOK p q c)

theorem range_join (p q : Problem) (c : Code) (s a b : Nat)
    (h : chartRange p q c s a = true) (k : chartRange p q c (s+a) b = true) :
    chartRange p q c s (a+b) = true := by
  unfold chartRange at *
  rw [← List.range'_append_1,List.all_append,h,k]
  rfl

theorem compatible_of (p q : Problem) (c : Code)
    (states : pointsOK p q c = true) (inverse : pointsOK q p c.swap = true)
    (charts : chartRange p q c 0 p.options.size = true) : Compatible p q c := by
  have point (x : Nat) (hx : x < p.n) := List.all_eq_true.mp states x (List.mem_range.mpr hx)
  have back (y : Nat) (hy : y < q.n) := List.all_eq_true.mp inverse y (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at point back
  constructor
  · intro x hx
    exact (point x hx).1.1.1.1.1.1.1.1
  · intro y hy
    exact ⟨slot c.inverseStates y,(back y hy).1.1.1.1.1.1.1.1⟩
  · intro x hx
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,b1⟩,b2⟩,b3⟩,r1⟩,r2⟩,r3⟩,tag⟩,order⟩ := point x hx
    exact ⟨b1,b2,b3,r1,r2,r3,tag,order⟩
  · intro i hi
    have hi' : i ∈ List.range' 0 p.options.size :=
      List.mem_range'.mpr ⟨i,hi,by simp⟩
    have cc := List.all_eq_true.mp charts i hi'
    simp only [chartsOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
      List.mem_range] at cc
    refine ⟨cc.1.1.1,cc.1.1.2,cc.1.2,fun x hx => (cc.2 x hx).1,?_⟩
    intro x hx hb
    simpa [hb] using (cc.2 x hx).2

#print axioms compatible_of
end Census.EndpointTransport
