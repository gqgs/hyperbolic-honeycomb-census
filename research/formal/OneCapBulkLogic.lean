import OneCapBulkPredicates
import FlagSupportRoutes

/-! A supporting height for each physical vertex and an anchored forest
for each shared-rank mask replace quadratic tables of separators and
pairwise paths. This interpretation keeps the checked input component-local. -/
namespace Census.OneCap.Bulk
open Projective FlagSupportRoutes
structure GeometryFacts (b : ComponentId) : Prop where
  self : ∀ i r, eval4 (score b i) (coordinate b i r) = height b r (vid b i r)
  strict : ∀ i r v, vid b i r ≠ v → eval4 (score b i) (point b r v) < height b r v
  tip : ∀ i j, vid b i (omitted b) = vid b j (omitted b)
  allowed : ∀ i m, has m (omitted b) = true → ∀ r ∈ route b i m, has m r=false
  ends : ∀ i m, has m (omitted b) = true →
    (route b i m).foldl (fastNext b) i = anchor b (faceKey b i m)
  back : ∀ i r, fastNext b (fastNext b i r) r=i
  edge : ∀ i r, embed b (fastNext b i r)=ResidueData.nextRow (embed b i) r

/-- A component can be interpreted and tested without loading certificates
for any other component. -/
theorem GeometryFacts.ofChecks (b : ComponentId)
    (rows : ∀ i, rowCond b i = true) (scores : ∀ i, geoCond b i = true)
    (paths : ∀ i, pathCond b i = true) : GeometryFacts b where
  self i r := by
    simpa only [coordinate,if_pos rfl] using (of_decide_eq_true (scores i) r (vid b i r))
  strict i r v h := by simpa only [if_neg h] using (of_decide_eq_true (scores i) r v)
  tip i j := ((of_decide_eq_true (rows i)).2.1).trans ((of_decide_eq_true (rows j)).2.1).symm
  allowed i m h := (of_decide_eq_true (paths i) m h).2
  ends i m h := (of_decide_eq_true (paths i) m h).1
  back i r := ((of_decide_eq_true (rows i)).2.2.1 r).2
  edge i r := ((of_decide_eq_true (rows i)).2.2.1 r).1

def common (b : ComponentId) (i j : Row b) (r : Fin 4) := vid b i r=vid b j r
instance (b : ComponentId) (i j : Row b) (r : Fin 4) : Decidable (common b i j r) :=
  inferInstanceAs (Decidable (vid b i r=vid b j r))
def sep (b : ComponentId) (i j : Row b) : Z4 := FlagSupportRoutes.difference (score b i) (score b j)
def pairMask (b : ComponentId) (i j : Row b) := bitsOf (fun r => decide (common b i j r))
def word (b : ComponentId) (i j : Row b) : List (Fin 4) :=
  let m := pairMask b i j
  route b i m ++ (route b j m).reverse

namespace GeometryFacts
variable {b : ComponentId} (C : GeometryFacts b)
private theorem eval_eq (l p : Z4) : value l p=eval4 l p := by
  simp [value,eval4,ResidueData.fourSum,Fin.sum_univ_four]

include C

theorem pairOn (i j : Row b) (r : Fin 4) (h : common b i j r) :
    coordinate b i r = coordinate b j r ∧ (∑ k, sep b i j k * coordinate b i r k) = 0 := by
  exact FlagSupportRoutes.on (vid:=vid b) (p:=point b) (score:=score b) (peak:=height b)
    (fun i r => (eval_eq _ _).trans (C.self i r)) i j r h

theorem pairOff (i j : Row b) (r : Fin 4) (h : ¬ common b i j r) :
    0 < (∑ k, sep b i j k * coordinate b i r k) ∧ (∑ k, sep b i j k * coordinate b j r k) < 0 := by
  exact FlagSupportRoutes.off (vid:=vid b) (p:=point b) (score:=score b) (peak:=height b)
    (fun i r => (eval_eq _ _).trans (C.self i r))
    (fun i r v ne => (eval_eq _ _).trans_lt (C.strict i r v ne)) i j r h

theorem pairTip (i j : Row b) : common b i j (omitted b) := C.tip i j

private theorem maskTip (i j : Row b) : has (pairMask b i j) (omitted b)=true := by
  simp only [pairMask,bitsOf_apply,decide_eq_true_eq]
  exact C.pairTip i j

omit C in
private theorem sameKey (i j : Row b) :
    faceKey b i (pairMask b i j) = faceKey b j (pairMask b i j) := by
  apply congrArg pack4Nat
  funext r
  simp only [pairMask,bitsOf_apply]
  by_cases h : common b i j r
  · simp [h,show vid b i r=vid b j r from h]
  · simp [h]

theorem pairAllowed (i j : Row b) (r : Fin 4) (hr : r ∈ word b i j) : ¬common b i j r := by
  let m := pairMask b i j
  have ok (s : Row b) : r ∈ route b s m → has m r=false :=
    fun h => C.allowed _ _ (C.maskTip i j) r h
  have gate : has m r=false := by
    rcases List.mem_append.mp hr with h|h
    · exact ok _ h
    · exact ok _ (List.mem_reverse.mp h)
  simpa only [m,pairMask,bitsOf_apply,decide_eq_false_iff_not] using gate

theorem pairPath (i j : Row b) :
    (word b i j).foldl ResidueData.nextRow (embed b i) = embed b j := by
  let m := pairMask b i j
  have fixed := C.maskTip i j
  have meet : (route b i m).foldl (fastNext b) i = (route b j m).foldl (fastNext b) j := by
    rw [C.ends _ _ fixed,C.ends _ _ fixed,sameKey i j]
  rw [mapWalk (step:=fastNext b) (embed b) C.edge]
  exact congrArg (embed b) (FlagSupportRoutes.join (fastNext b) C.back meet)
end GeometryFacts
#print axioms GeometryFacts.pairPath
#print axioms GeometryFacts.pairOff
end Census.OneCap.Bulk
