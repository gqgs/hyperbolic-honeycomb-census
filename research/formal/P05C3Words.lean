import P05C3Covered

namespace Census.P05C3Rup.Word
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
attribute [local irreducible] fullSolutions
set_option Elab.async false

def Scope (keys : Nat → List Nat) (n w : Nat) := ∀ ids ∈ fullSolutions p0_5,
  OutsideKeys keys n ids → Sat (mask ids).testBit w

def source (t : Nat) : Source :=
  let k := t/8
  match t%8 with
  | 0 => .known (.original (.row k))
  | 1 => .known (.original .clash)
  | 2 => .known (.original (.polygon k))
  | 3 => .known (.leftBank k)
  | 4 => .known (.rightBank k)
  | _ => .outside k

def init (word : Nat → Nat) (raw keys : Nat → List Nat) (n : Nat) (hint : Nat → Nat) (j : Nat) :=
  mask (raw j) == word j && checkedSource raw keys n (fun i => source (hint i)) j

theorem init_sound {w raw keys n hint j} (h : init w raw keys n hint j=true) : Scope keys n (w j) := by
  obtain ⟨eq,valid⟩ := Bool.and_eq_true_iff.mp h
  intro ids sol off
  rw [←beq_iff_eq.mp eq,FiberComplement.bits_eq (raw j)]
  exact (sat_bits _ _).mpr (covered_input valid ids sol off)

def CheckRegion (w : Nat → Nat) (a n : Nat) :=
  ∀ j, a≤j → j<a+n → ∃ s : Step, BitRup.pass w 11 j s=true

theorem region {w : Nat → Nat} {st : Nat → Step} {a n : Nat}
    (h : (List.range n).all (fun d => BitRup.pass w 11 (a+d) (st (a+d)))=true) :
    CheckRegion w a n := fun j lo hi => ⟨st j,span (test:=fun k => BitRup.pass w 11 k (st k)) h j lo hi⟩

theorem joinRegion {w a n m} (x : CheckRegion w a n) (y : CheckRegion w (a+n) m) :
    CheckRegion w a (n+m) := by
  intro j lo hi
  by_cases h : j<a+n
  · exact x j lo h
  · exact y j (by omega) (by omega)

theorem complete {w keys n first stop} (sources : ∀ j<first,Scope keys n (w j))
    (proof : CheckRegion w first (stop-first)) (bound : first≤stop) (j : Nat) (hj : j<stop) :
    Scope keys n (w j) := by
  intro ids sol off
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases old : j<first
    · exact sources j old ids sol off
    · obtain ⟨s,h⟩ := proof j (by omega) (by omega)
      exact BitRup.learned _ w 11 j s h (fun i hi => ih i hi (by omega))

theorem conclude {keys n s rows w} (actual : rows=problem.rows.map mask)
    (hits : ∀ j<n,DirectTreeUpper.hits rows (mask (keys j))=true)
    (h : Scope keys n w) (eq : w=FiberComplement.negative s) : count p0_5 (mask s)≤n := by
  apply bounded actual hits
  intro ids real off
  apply (sat_bits _ _).mp
  rw [←FiberComplement.bits_eq]
  change Sat (mask ids).testBit (FiberComplement.negative s)
  rw [←eq]
  exact h ids real off

def digits (radix : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => v%radix :: digits radix n (v/radix)

def unpack (v : Nat) := digits 2048 (v%64) (v/64)

#print axioms complete
#print axioms conclude
end Census.P05C3Rup.Word
