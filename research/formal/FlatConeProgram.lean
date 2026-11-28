import ConeTreeProgram

/-! Every row describes one geometric cone by three indices in a common ray table.
A strict earlier-row dependency makes the integer checks independent of the height
of a recursively evaluated proof expression. -/
namespace Census.FlatConeProgram
open VertexConeCover ConeTreeProgram

structure Flat (J : Type*) where
  op : Nat → Nat
  lo : Nat → Nat
  hi : Nat → Nat
  own : Nat → J
  x : Nat → Nat
  y : Nat → Nat
  z : Nat → Nat
  ray : Nat → Ray
  a : Nat → Int
  b : Nat → Int
  g : Nat → Int

variable {J : Type*} (P : Flat J) (n : J → Fin 3 → Ray)

def dot3 (x y : Ray) : Int := x 0*y 0+x 1*y 1+x 2*y 2
theorem dot3_eq (x y : Ray) : dot3 x y = dotI x y := by
  simp [dot3,dotI,Fin.sum_univ_three]

def goodRay (r : Ray) (i : Nat) := decide (
    0 ≤ dot3 (n (P.own i) 0) r ∧ 0 ≤ dot3 (n (P.own i) 1) r ∧ 0 ≤ dot3 (n (P.own i) 2) r)
def one (i : Nat) : Bool :=
  let l := P.lo i
  let r := P.hi i
  if P.op i = 0 then goodRay P n (P.ray (P.x i)) i && goodRay P n (P.ray (P.y i)) i &&
    goodRay P n (P.ray (P.z i)) i
  else if P.op i = 1 then decide (l<i ∧ P.x l=P.y i ∧ P.y l=P.z i ∧ P.z l=P.x i)
  else decide (l<i ∧ r<i ∧ P.x l=P.x i ∧ P.z l=P.z i ∧ P.x r=P.y l ∧ P.y r=P.y i ∧ P.z r=P.z i ∧
    0<P.a i ∧ 0<P.b i ∧ 0<P.g i ∧ ∀ h : Fin 3, between (P.a i) (P.b i) (P.ray (P.x i)) (P.ray (P.y i)) h =
    P.g i * P.ray (P.y l) h)

theorem goodRay_sound (r : Ray) (i : Nat) (ok : goodRay P n r i = true) (h : Fin 3) :
    0 ≤ dotI (n (P.own i) h) r := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true ok
  fin_cases h <;> simp only [dot3_eq] at * <;> assumption

theorem one_sound {N : Nat} (cert : ∀ i<N, one P n i=true) (i : Nat) (hi : i<N) :
    Tree n (P.ray (P.x i)) (P.ray (P.y i)) (P.ray (P.z i)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have check := cert i hi
    unfold one at check
    dsimp only at check
    split at check
    · obtain ⟨⟨x,y⟩,z⟩ := (by simpa only [Bool.and_eq_true] using check :
        (goodRay P n (P.ray (P.x i)) i = true ∧ goodRay P n (P.ray (P.y i)) i = true) ∧ _)
      exact .leaf _ (fun h => ⟨goodRay_sound _ _ _ _ x h,goodRay_sound _ _ _ _ y h,goodRay_sound _ _ _ _ z h⟩)
    split at check
    · obtain ⟨d,a,b,c⟩ := of_decide_eq_true check
      apply Tree.rotate
      simpa only [a,b,c] using ih (P.lo i) d (lt_trans d hi)
    obtain ⟨l,r,xl,zl,xr,yr,zr,pa,pb,pg,eq⟩ := of_decide_eq_true check
    apply Tree.splitTo (m:=P.ray (P.y (P.lo i))) (P.a i) (P.b i) (P.g i) pa pb pg (funext eq)
    · simpa only [xl,zl] using ih (P.lo i) l (lt_trans l hi)
    · simpa only [xr,yr,zr] using ih (P.hi i) r (lt_trans r hi)

end Census.FlatConeProgram
