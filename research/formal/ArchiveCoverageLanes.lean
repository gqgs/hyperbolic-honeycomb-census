import ArchiveCoverage

/-! A checked target chart can certify an entire set of source bit-column
indices. The target chart covering an output flag is supplied by its actual
successful selector assembly. -/
namespace Census.ArchiveCoverage
open EndpointPartition TrivialMask PositiveSearch

def laneMatch (p q : Problem) (h x i k : Nat) : Bool :=
  match p.options[i]?, q.options[k]? with
  | some a, some b => a.domain.testBit x && (slot h (slot a.value x) == slot b.value (slot h x))
  | _, _ => false

def LaneCover (p q : Problem) (h s t : Nat) : Prop :=
  ∀ k, t.testBit k=true → ∀ x : Fin p.n, active q (slot h x.val) k=true →
    ∃ i, s.testBit i=true ∧ laneMatch p q h x.val i k=true

theorem zero_of_lanes {p q : Problem} {h s t e f : Nat} {is js : List Nat}
    (fixed : Static p q h) (cp : clean p=true) (cq : clean q=true)
    (sa : assembled p is=some e) (ta : assembled q js=some f)
    (bs : mask is=s) (bt : mask js=t) (ok : LaneCover p q h s t) : EqZero p h e f := by
  intro x
  have ct := (of_assembly q js f ta).count (slot h x.val)
  have pos : 0 < js.countP (active q (slot h x.val)) := by
    rw [ct]; simp [fixed.bound x]
  obtain ⟨k,hk,activeK⟩ := List.countP_pos_iff.mp pos
  obtain ⟨i,hi,matchIK⟩ := ok k (by simpa [←bt] using hk) x activeK
  have mem : i∈is := by simpa [←bs] using hi
  cases si : p.options[i]? with
  | none => simp [laneMatch,si] at matchIK
  | some a =>
    cases tk : q.options[k]? with
    | none => simp [laneMatch,si,tk] at matchIK
    | some b =>
      have pair : a.domain.testBit x.val=true ∧ slot h (slot a.value x.val) = slot b.value (slot h x.val) := by
        simpa [laneMatch,si,tk] using matchIK
      have dom : b.domain.testBit (slot h x.val)=true := by simpa [active,tk] using activeK
      rw [installed_lane cp sa mem x.isLt si pair.1,installed_lane cq ta hk (fixed.bound x) tk dom]
      exact pair.2

theorem equivalent_of_lanes {p q : Problem} {h s t : Nat} (fixed : Static p q h)
    (cp : clean p=true) (cq : clean q=true) (ok : LaneCover p q h s t) : Equivalent p s q t := by
  intro hp hq is js e f a b _ _ bs bt sa ta u v
  exact maps_of_projection hp a hq b fixed (zero_of_lanes fixed cp cq sa ta bs bt ok) u v

#print axioms equivalent_of_lanes
end Census.ArchiveCoverage
