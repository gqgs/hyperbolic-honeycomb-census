import FlagSupportRoutes
import FlagStarPairMarks
import FlagStarComponent

/-! Finite integer evidence for a vertex fan. Nothing in this record refers to
the states or labels of an endpoint marking. The incidence key for a mask
retains the vertex IDs on precisely its selected ranks. -/
namespace Census.FlagTemplateGeometry
open Projective Geometry KleinFlagSimplex FlagStarArithmetic FlagVertexStars FlagSupportRoutes

abbrev Mask := Fin 4 → Bool

def key {I : Type*} {n : Fin 4 → Nat} (id : I → (r : Fin 4) → Fin (n r))
    (i : I) (m : Mask) (r : Fin 4) : Option (Fin (n r)) :=
  if m r then some (id i r) else none

structure Evidence {I : Type*} (F : I → Data) (a : Fin 4) (step : I → Fin 4 → I) where
  n : Fin 4 → Nat
  id : I → (r : Fin 4) → Fin (n r)
  coordinate : (r : Fin 4) → Fin (n r) → Z4
  factor : I → Fin 4 → Int
  positive : ∀ i r, 0 < factor i r
  columns : ∀ i r h, (F i).corners r h = factor i r * coordinate r (id i r) h
  weight : I → Z4
  height : (r : Fin 4) → Fin (n r) → Int
  self : ∀ i r, value (weight i) (coordinate r (id i r)) = height r (id i r)
  strict : ∀ i r v, id i r ≠ v → value (weight i) (coordinate r v) < height r v
  tip : ∀ i j, id i a = id j a
  stays : ∀ i r, r ≠ a → ∀ t, t ≠ r → id i t = id (step i r) t
  changes : ∀ i r, r ≠ a → id i r ≠ id (step i r) r
  back : ∀ i r, r ≠ a → step (step i r) r = i
  route : I → Mask → List (Fin 4)
  anchor : ((r : Fin 4) → Option (Fin (n r))) → I
  avoids : ∀ i m, m a = true → ∀ r ∈ route i m, m r = false
  ends : ∀ i m, m a = true → (route i m).foldl step i = anchor (key id i m)

namespace Evidence
variable {I : Type*} {F : I → Data} {a : Fin 4} {step : I → Fin 4 → I} (E : Evidence F a step)
include E

theorem evaluate (i : I) (l : Z4) (r : Fin 4) :
    atCorner (F i) l r = E.factor i r * value l (E.coordinate r (E.id i r)) := by
  simp only [atCorner,value,E.columns,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

def marks (i j : I) : PairMarks (F i) (F j) a where
  row := difference (E.weight i) (E.weight j)
  shared r := E.id i r = E.id j r
  tip := E.tip i j
  on r h := by
    have e := FlagSupportRoutes.on E.self i j r h
    refine ⟨?_,?_,?_⟩
    · intro k
      simp only [E.columns,h]
      ring
    · rw [E.evaluate,e.2,mul_zero]
    · rw [E.evaluate,← e.1,e.2,mul_zero]
  off r h := by
    have e := FlagSupportRoutes.off E.self E.strict i j r h
    simp only [E.evaluate]
    exact ⟨mul_pos (E.positive ..) e.1,mul_neg_of_pos_of_neg (E.positive ..) e.2⟩

def cover (valid : ∀ i, (F i).Valid) : ScoreCover F a where
  weight := E.weight
  across i r := step i r.val
  valid := valid
  zero i r t ne := ((E.marks i _).on t (E.stays i r.val r.property t ne)).2.1
  strict i r := ((E.marks i _).off r.val (E.changes i r.val r.property)).1

theorem apex_eq (valid : ∀ i, (F i).Valid) (i j : I) :
    (F i).point (valid i) a = (F j).point (valid j) a := by
  have m := ((E.marks i j).on a (E.tip i j)).1
  have eq (r : Fin 4) :
      hom ((F i).point (valid i) a).val r = hom ((F j).point (valid j) a).val r := by
    simp only [KleinFlagSimplex.Data.point_hom]
    exact (div_eq_div_iff (by exact_mod_cast ((valid i).future a).ne')
      (by exact_mod_cast ((valid j).future a).ne')).mpr (by exact_mod_cast m r)
  exact flat_inj (Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2)))

def mask (i j : I) : Mask := fun r => decide (E.id i r = E.id j r)
def path (i j : I) : List (Fin 4) := E.route i (E.mask i j) ++ (E.route j (E.mask i j)).reverse

private theorem key_eq (i j : I) : key E.id i (E.mask i j) = key E.id j (E.mask i j) := by
  funext r
  by_cases h : E.id i r = E.id j r <;> simp [mask,key,h]

private theorem fixed (i j : I) : E.mask i j a = true := decide_eq_true (E.tip i j)

theorem crosses (i j : I) (r : Fin 4) (hr : r ∈ E.path i j) : E.id i r ≠ E.id j r := by
  have avoid (k : I) := E.avoids k (E.mask i j) (E.fixed i j)
  have f : E.mask i j r = false := by
    rcases List.mem_append.mp hr with h|h
    · exact avoid _ r h
    · exact avoid _ r (List.mem_reverse.mp h)
  exact of_decide_eq_false f

private theorem returnAlong (m : Mask) (ha : m a = true) (w : List (Fin 4))
    (hw : ∀ r ∈ w, m r = false) (i : I) : w.reverse.foldl step (w.foldl step i) = i := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih =>
    have hr : r ≠ a := by
      rintro rfl
      have := hw _ List.mem_cons_self
      simp_all
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      ih (fun s hs => hw s (List.mem_cons_of_mem r hs)),E.back i r hr]

theorem path_end (i j : I) : (E.path i j).foldl step i = j := by
  let m := E.mask i j
  have ha := E.fixed i j
  have meet : (E.route i m).foldl step i = (E.route j m).foldl step j := by
    rw [E.ends i m ha,E.ends j m ha,E.key_eq]
  rw [path,List.foldl_append,meet]
  exact E.returnAlong m ha _ (E.avoids j m ha) j

/-- Equality of two normalized corners forces equality of their finite IDs.
A separating score would take opposite strict signs on the same projective ray. -/
theorem id_of_point_eq (valid : ∀ i, (F i).Valid) {i j : I} (r : Fin 4)
    (eq : (F i).point (valid i) r = (F j).point (valid j) r) : E.id i r = E.id j r := by
  by_contra h
  have signs := (E.marks i j).off r h
  have col : columnPair ((F i).corners r) ((F j).corners r) := by
    intro k
    have p := congrArg (fun z : Point => hom z.val k) eq
    change hom ((F i).point (valid i) r).val k = hom ((F j).point (valid j) r).val k at p
    simp only [Data.point_hom] at p
    have c := (div_eq_div_iff (by exact_mod_cast ((valid i).future r).ne')
      (by exact_mod_cast ((valid j).future r).ne')).mp p
    exact_mod_cast c
  have e := compatible (F i) (F j) (E.marks i j).row r col
  exact (mul_pos signs.1 ((valid j).future r)).not_ge
    (e.symm ▸ (mul_neg_of_neg_of_pos signs.2 ((valid i).future r)).le)

theorem rows_of_ids {i j : I} (same : ∀ r, E.id i r=E.id j r) : i=j := by
  have no : E.path i j=[] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => E.crosses i j r hr (same r)
  simpa only [no,List.foldl_nil] using E.path_end i j

end Evidence
#print axioms Evidence.cover
#print axioms Evidence.path_end
end Census.FlagTemplateGeometry
