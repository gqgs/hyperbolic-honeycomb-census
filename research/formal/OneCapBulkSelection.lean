import OneCapBulkIndex
import Mathlib.Tactic.FinCases

/-! Select one certified component row over every endpoint, omitted rank
and observed flag state. The stored representative can fall in any one of
the consecutive component intervals for the chosen type. -/
namespace Census.OneCap.Bulk
set_option maxRecDepth 80000
set_option maxHeartbeats 0

/-- One six-bit component index per flag state, in increasing state order.
The kernel rechecks each selected row against its requested triple. -/
def componentWords : Array Nat := #[0,17775751919976695282433548691979114831407844089140534391858455052952478117666068452516558187100639297,42213071944267934099939487805675873065043718835302544790227588468355031150996860139656200415886484105,61972112342954007871798675556285240667401908949872217726760599976068283995746661074408584369524790548,64437100717416986216434351325877861176118769265679401301686194372966234389111773230203816770710919005,79990883647137923353473589985466549186251038294692335034859284524431571762995532317947769439462746014,102206775980739198533850599915199724077401581358896869946461662142896458505564677981118345045472078245,117590756682089478821246720240459564976879294666499428573256117308777883819404565720786368722303650799]

def selected (e : Fin 2) (a : Fin 4) (q : Fin 56) : ComponentId :=
  Fin.ofNat 54 ((componentWords[4*e.val+a.val]! >>> (6*q.val)) % 64)

def selectedRow (e : Fin 2) (a : Fin 4) (q : Fin 56) : Row (selected e a q) :=
  let b := selected e a q
  Fin.ofNat _ ((ResidueData.representative e a q).val - start b)

private def selectionOK (e : Fin 2) (a : Fin 4) (q : Fin 56) : Bool :=
  let b := selected e a q
  decide (endpoint b = e ∧ omitted b = a ∧ ResidueData.state (embed b (selectedRow e a q)) = q)

private theorem selection_pass (e : Fin 2) (a : Fin 4) : ∀ q, selectionOK e a q = true := by
  fin_cases e <;> fin_cases a <;> decide +kernel

theorem selected_spec (e : Fin 2) (a : Fin 4) (q : Fin 56) :
    endpoint (selected e a q) = e ∧ omitted (selected e a q) = a ∧
    ResidueData.state (embed (selected e a q) (selectedRow e a q)) = q :=
  of_decide_eq_true (selection_pass e a q)

#print axioms selected_spec
end Census.OneCap.Bulk
