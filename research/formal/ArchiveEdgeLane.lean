import ArchiveEdgeGeometry
import PositiveSearch

/-! A single support-mask intersection validates the observation at one
crossed edge of an already realized record. The lookup table is shared by
every record in the original subgroup table. -/
namespace Census.ArchiveEdge
open TrivialMask PositiveSearch

def possible (p : Problem) (x : Nat) (post : Nat → Nat) (v i : Nat) : Bool :=
  (p.options[i]?).any fun a => a.domain.testBit x && post (slot a.value x) == v

def support (p : Problem) (x : Nat) (post : Nat → Nat) (v : Nat) : Nat :=
  mask ((List.range p.options.size).filter (possible p x post v))

theorem observed_of_intersection {p : Problem} {ids : List Nat} {e m x v : Nat} (post : Nat → Nat)
    (hc : clean p=true) (he : assembled p ids=some e) (bits : mask ids=m) (hx : x<p.n)
    (hit : m &&& support p x post v ≠ 0) : post (slot e x)=v := by
  obtain ⟨i,bi⟩ := Nat.exists_testBit_of_ne_zero hit
  rw [Nat.testBit_and,Bool.and_eq_true] at bi
  have selected : i∈ids := by simpa [←bits] using bi.1
  have poss : possible p x post v i=true := by
    have member : i∈(List.range p.options.size).filter (possible p x post v) := by
      simpa [support] using bi.2
    exact (List.mem_filter.mp member).2
  cases get : p.options[i]? with
  | none => simp [possible,get] at poss
  | some u =>
    have facts : u.domain.testBit x = true ∧ post (slot u.value x)=v := by
      simpa [possible,get] using poss
    rw [installed_lane hc he selected hx get facts.1,facts.2]

theorem decoded_observation {p : Problem} {m x v} (post : Nat → Nat)
    (good : Good p) (hc : clean p=true) (seen : m∈(fullSolutions p).map mask) (hx : x<p.n)
    (hit : m &&& support p x post v ≠ 0) : post (slot (decoded p m) x)=v := by
  obtain ⟨ids,_,bits,he⟩ := decode_trace good seen
  exact observed_of_intersection post hc he bits hx hit

#print axioms observed_of_intersection
#print axioms decoded_observation
end Census.ArchiveEdge
