import P05C3Rup
import P05Chart2Left
import P05Chart2Right

namespace Census.P05C3Rup
open TrivialMask TrivialChain.p0_5 P05Chart2.DAG TrivialCompact
set_option Elab.async false

inductive Input where
  | original (hint : Hint)
  | leftBank (j : Nat)
  | rightBank (j : Nat)
deriving Inhabited

def bankOK (key : Nat → Key) (stop j : Nat) (cl : List Nat) :=
  let xs := cl.map (fun x => x/2)
  decide (j<stop) && (key j).top==0 && (key j).seed==mask xs && bankClause xs==cl

private theorem bank_holds {key stop j cl} (covered : Interval key 0 stop)
    (ok : bankOK key stop j cl=true) : Holds cl := by
  let xs := cl.map fun x => x/2
  obtain ⟨a,b,c,d⟩ : j<stop ∧ (key j).top=0 ∧ (key j).seed=mask xs ∧ bankClause xs=cl := by
    simpa only [bankOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc,xs] using ok
  rw [←d]
  exact (zero_iff xs).mp (Nat.eq_zero_of_le_zero (Fast.finishAt covered a c b))

def inputOK (row : Nat → List Nat) (source : Nat → Input) (j : Nat) :=
  match source j with
  | .original h => geometry row (fun _ => h) j
  | .leftBank k => bankOK P05Chart2Left.key 92765 k (row j)
  | .rightBank k => bankOK P05Chart2Right.key 85988 k (row j)

theorem input_holds {row source j} (ok : inputOK row source j=true) : Holds (row j) := by
  cases h : source j with
  | original hint =>
    exact of_geometry (hint:=fun _ => hint) (by simpa only [inputOK,h] using ok)
  | leftBank k =>
    exact bank_holds P05Chart2Left.ok0_92765 (by simpa only [inputOK,h] using ok)
  | rightBank k =>
    exact bank_holds P05Chart2Right.ok0_85988 (by simpa only [inputOK,h] using ok)

#print axioms input_holds
end Census.P05C3Rup
