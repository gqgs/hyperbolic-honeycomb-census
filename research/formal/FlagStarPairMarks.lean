import FlagStarSeparators
/-! Physical interpretation of paired vertices and a separator in primitive
homogeneous coordinates. Stored primitive columns may differ from the
actual flag matrices by independent positive factors. -/
namespace Census.FlagStarArithmetic
open Projective KleinFlagSimplex

def columnPair (v w : Z4) : Prop := ∀ k, v k * w 3 = w k * v 3

theorem compatible (L R : Data) (l : Z4) (i : Fin 4) (h : columnPair (L.corners i) (R.corners i)) :
    atCorner L l i * R.corners i 3 = atCorner R l i * L.corners i 3 := by
  simp only [atCorner,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc,h k,← mul_assoc]

theorem cornerSide (F : Data) (v : F.Valid) (a i : Fin 4) :
    atCorner F (F.adj a) i = if a=i then F.factor else 0 := v.left a i

theorem sideOnMatched {L R : Data} (lv : L.Valid) (rv : R.Valid) (a i : Fin 4)
    (h : columnPair (L.corners i) (R.corners i)) :
    0 ≤ atCorner L (R.adj a) i ∧ (a=i → 0 < atCorner L (R.adj a) i) := by
  have eq := compatible L R (R.adj a) i h
  rw [cornerSide R rv] at eq
  split_ifs at eq with e
  · have pos : 0 < atCorner L (R.adj a) i * R.corners i 3 := eq ▸ mul_pos rv.positive (lv.future i)
    have out := pos_of_mul_pos_left pos (rv.future i).le
    exact ⟨out.le,fun _ => out⟩
  · rw [zero_mul] at eq
    have z := (mul_eq_zero.mp eq).resolve_right (rv.future i).ne'
    simp [z,e]

structure PairMarks (L R : Data) (a : Fin 4) where
  row : Z4
  shared : Fin 4 → Prop
  tip : shared a
  on : ∀ i, shared i → columnPair (L.corners i) (R.corners i) ∧ atCorner L row i=0 ∧ atCorner R row i=0
  off : ∀ i, ¬shared i → 0<atCorner L row i ∧ atCorner R row i<0

namespace PairMarks
variable {L R : Data} {a : Fin 4} (C : PairMarks L R a)
protected def separator : Separator L R a where
  row := C.row
  left i := by
    by_cases h : C.shared i
    · exact (C.on i h).2.1.ge
    · exact (C.off i h).1.le
  right i := by
    by_cases h : C.shared i
    · exact (C.on i h).2.2.le
    · exact (C.off i h).2.le
  apex := (C.on a C.tip).2.2

def clip (lv : L.Valid) (rv : R.Valid) : ClipTest L R a :=
  .separated C.separator lv rv (fun i eq => by
    have share : C.shared i := by
      by_contra h
      exact (C.off i h).1.ne' eq
    exact (sideOnMatched lv rv a i (C.on i share).1).1)
    ((sideOnMatched lv rv a a (C.on a C.tip).1).2 rfl)

def panel (lv : L.Valid) (rv : R.Valid) (r : Fin 4) (off : ¬C.shared r) : PanelTest L R a r :=
  .separated C.separator lv rv (C.off r off).1
end PairMarks

#print axioms PairMarks.clip
#print axioms PairMarks.panel
end Census.FlagStarArithmetic
