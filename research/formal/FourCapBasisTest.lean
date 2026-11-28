import FourCapPrimalEdges
import ResidueFanTables

/-! A four-ray Gram test bounds the action of the entire root stabilizer.
The candidates are checked against words of the already constructed passive
corner residue. -/
namespace Census.FourCap.BasisTest
open FourCapPrimal PrimalOrbit

def dp (a b : Fin 30) := Links.dot (linkRay a) (linkRay b)
def orth (a b c : Fin 30) := dp a b = 0 ∧ dp a c = 0 ∧ dp b c = 0
def mark (a b c d : Fin 30) := dp a d = dp 0 1 ∧ dp b d = dp 13 1 ∧ dp c d = dp 14 1
instance (a b c : Fin 30) : Decidable (orth a b c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (a b c d : Fin 30) : Decidable (mark a b c d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def words (n : Fin 24) := (CornerTable.entry 7 n).word
def image (n : Fin 24) (a : Fin 30) := word edgeStep (words n) a

def basisRow (a : Fin 30) := decide (∀ b c : Fin 30, orth a b c →
    (∃ d, mark a b c d) → ∃ n, a = image n 0 ∧ b = image n 13 ∧ c = image n 14)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row_ok (a : Fin 30) : basisRow a = true := by fin_cases a <;> decide +kernel

theorem listed (a b c d : Fin 30) (o : orth a b c) (m : mark a b c d) :
    ∃ n, a = image n 0 ∧ b = image n 13 ∧ c = image n 14 :=
  of_decide_eq_true (row_ok a) b c o ⟨d,m⟩

theorem canonicalOrth : orth 0 13 14 := by decide +kernel

#print axioms listed
end Census.FourCap.BasisTest
