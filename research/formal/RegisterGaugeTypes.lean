import RegisterGaugeData
import RegisterGaugeRows

/-! Every accepted endpoint on any of the 35 supplied subgroup tables uses
only the 32 listed rank/metric transitions. These facts are about the
literal problem tables and a passing endpoint, independently of how that
endpoint was found. -/
namespace Census.RegisterGauge
open EndpointRegister
set_option maxRecDepth 80000
set_option maxHeartbeats 0

def legal (s : Fin 7) (r : Fin 4) (t : Fin 7) : Prop :=
  source (index s r t) = s ∧ direction (index s r t) = r ∧ target (index s r t) = t
instance (s : Fin 7) (r : Fin 4) (t : Fin 7) : Decidable (legal s r t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def decodeType (p : Problem) (x : Nat) : Fin 7 := Fin.ofNat 7 (slot p.tags x)
def stateType {p : Problem} (x : Fin p.n) : Fin 7 := decodeType p x.val

def orderOf (s : Fin 7) : Nat := (#[6,6,6,6,4,3,3] : Array Nat)[s.val]!

private theorem gate_iff (s t : Fin 7) (r : Fin 4) : gate r s.val t.val = true ↔ legal s r t := by
  have check : ∀ (s t : Fin 7) (r : Fin 4), gate r s.val t.val = true ↔ legal s r t := by decide +kernel
  exact check s t r

private theorem order_rule (t : Fin 7) : rawOrder t.val = orderOf t := by fin_cases t <;> decide +kernel

theorem supplied_rows : suppliedTables.all rowsOK = true := raw_table_rows

private theorem row {p : Problem} (hp : p ∈ suppliedTables) (x : Fin p.n) :
    let s := slot p.tags x.val
    s < 7 ∧ rawOrder s = slot p.orders x.val ∧ gate 1 s (slot p.tags (slot p.s₁ x.val)) = true ∧
    gate 2 s (slot p.tags (slot p.s₂ x.val)) = true ∧ gate 3 s (slot p.tags (slot p.s₃ x.val)) = true := by
  have rows := List.all_eq_true.mp supplied_rows p hp
  have h := List.all_eq_true.mp rows x.val (List.mem_range.mpr x.isLt)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem stateType_exact {p : Problem} (hp : p ∈ suppliedTables) (x : Fin p.n) :
    (stateType x).val = slot p.tags x.val := Nat.mod_eq_of_lt (row hp x).1

theorem order_exact {p : Problem} (hp : p ∈ suppliedTables) (x : Fin p.n) :
    orderOf (stateType x) = slot p.orders x.val := by
  rw [←order_rule,stateType_exact hp]
  exact (row hp x).2.1

private theorem zeroRows : ∀ s : Fin 7, legal s 0 s := by decide +kernel

theorem allowed {p : Problem} {endWord : Nat} (hp : p ∈ suppliedTables) (a : Accepted p endWord)
    (r : Fin 4) (x : Fin p.n) : legal (stateType x) r (stateType (a.rank r x)) := by
  by_cases z : r=0
  · subst r
    have same : stateType (a.rank 0 x) = stateType x :=
      congrArg (Fin.ofNat 7) (a.preserves_tag x).symm
    rw [same]
    exact zeroRows _
  · apply (gate_iff _ _ _).mp
    rw [stateType_exact hp,stateType_exact hp]
    have h := (row hp x).2.2
    fin_cases r
    · exact (z rfl).elim
    · exact h.1
    · exact h.2.1
    · exact h.2.2

theorem reverseIndex {s : Fin 7} {r : Fin 4} {t : Fin 7} (h : legal s r t) :
    index t r s = reverse (index s r t) := by
  have all : ∀ (s : Fin 7) (r : Fin 4) (t : Fin 7), legal s r t →
      index t r s = reverse (index s r t) := by decide +kernel
  exact all s r t h

#print axioms supplied_rows
#print axioms allowed
end Census.RegisterGauge
