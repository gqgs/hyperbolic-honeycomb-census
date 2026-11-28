import GeometricPhysicalChartWords
import GeometricPhysicalChartData
import LocalLinkRowCheck

namespace Census.Geometry.Recovery.PhysicalChart.Raw
open Census.LocalLinkTables

def alternate : Nat → Bool → List (Fin 2)
  | 0,_ => []
  | n+1,b => (if b then 1 else 0)::alternate n (!b)

def path (c : Case) (x : Flag) :=
  let code := pathCode c x
  alternate (code/2) (code%2 == 1)

def go (c : Case) (r : Fin 2) := LocalLinkTables.step c r.succ

def potential (c : Case) (image x : Flag) := run (go c) image (path c x)

def RowLaw (c : Case) (x : Flag) : Prop :=
  axis c (root c (axis c x)) = axis c x ∧
  potential c (root c (axis c x)) x = x ∧
  (∀ r, axis c (go c r x)=axis c x) ∧
  profileId c x < profileCount c ∧
  trace (go c) (tag c) x 19 false x=profileWord c (profileId c x)

instance (c : Case) (x : Flag) : Decidable (RowLaw c x) := by unfold RowLaw; infer_instance
def test (c : Case) (x : Nat) := decide (RowLaw c (Fin.ofNat 336 x))

def MaskLaw (c : Case) := ∀ (i : Fin (profileCount c)) (a : Fin 30),
  (mask c i).testBit a.val=decide (profileWord c i=profileWord c (profileId c (root c a)))

instance (c : Case) : Decidable (MaskLaw c) := by unfold MaskLaw; infer_instance
end Census.Geometry.Recovery.PhysicalChart.Raw
