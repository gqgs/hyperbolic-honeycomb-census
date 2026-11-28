import Links
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Covering

/-! A finite certificate for complete, face-to-face simplicial fans in three dimensions.
The coverage assertion is derived by maximizing the normalized supporting-plane value. -/
namespace Census.SiteFan
open Set
abbrev XYZ := ℝ × ℝ × ℝ
abbrev IV := Links.V

def triple {α : Type*} (a b c : α) (k : Fin 3) := if k = 0 then a else if k = 1 then b else c
def castV (a : IV) : XYZ := (a.1,a.2.1,a.2.2)
def dot (a b : XYZ) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def det (a b c : XYZ) := a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
  a.2.1*(b.1*c.2.2-b.2.2*c.1) + a.2.2*(b.1*c.2.1-b.2.1*c.1)
def idet (a b c : IV) := a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
  a.2.1*(b.1*c.2.2-b.2.2*c.1) + a.2.2*(b.1*c.2.1-b.2.1*c.1)
theorem cast_dot (a b : IV) : dot (castV a) (castV b) = (Links.dot a b : ℝ) := by
  simp [dot,castV,Links.dot]
theorem cast_det (a b c : IV) : det (castV a) (castV b) (castV c) = (idet a b c : ℝ) := by
  simp [det,castV,idet]

structure Data (I : Type*) where
  ray : I → Fin 3 → IV
  normal : I → IV
  height : I → Int
  across : I → Fin 3 → I
  next : I → I → Fin 3
  depth : I → I → Nat

namespace Data
variable {I : Type*} (F : Data I)
def entry (f g : I) (k : Fin 3) := Links.dot (F.normal g) (F.ray f k)

/-- Integer inequalities and a decreasing gallery length. All can be checked
before introducing real vectors, a quotient topology or an ambient metric. -/
structure Certificate : Prop where
  independent : ∀ f, idet (F.ray f 0) (F.ray f 1) (F.ray f 2) ≠ 0
  positive : ∀ f, 0 < F.height f
  own : ∀ f k, F.entry f f k = F.height f
  supports : ∀ f g k, F.entry f g k ≤ F.height g
  boundary : ∀ f k j, j ≠ k → F.entry f (F.across f k) j = F.height (F.across f k)
  opposite : ∀ f k, F.entry f (F.across f k) k < F.height (F.across f k)
  separates : ∀ f g, f ≠ g → F.entry f g (F.next f g) < F.height g
  decreases : ∀ f g, f ≠ g → F.depth (F.across f (F.next f g)) g < F.depth f g

def v (f : I) (k : Fin 3) := castV (F.ray f k)
noncomputable def coeff (f : I) (x : XYZ) (k : Fin 3) : ℝ :=
  let a := F.v f 0
  let b := F.v f 1
  let c := F.v f 2
  triple (det x b c) (det a x c) (det a b x) k / det a b c
noncomputable def score (g : I) (x : XYZ) : ℝ := dot (castV (F.normal g)) x / F.height g
def cone (f : I) : Set XYZ := {x | ∀ k, 0 ≤ F.coeff f x k}

variable {F}
theorem score_ray (h : F.Certificate) (f g : I) (k : Fin 3) :
    F.score g (F.v f k) ≤ 1 := by
  have pos : (0:ℝ) < F.height g := by exact_mod_cast h.positive g
  unfold score v
  rw [cast_dot,div_le_one pos]
  exact_mod_cast h.supports f g k

theorem score_eq {f g : I} {k : Fin 3} (h : F.Certificate) (a : F.entry f g k = F.height g) :
    F.score g (F.v f k) = 1 := by
  unfold score v
  rw [cast_dot,show Links.dot (F.normal g) (F.ray f k) = F.height g from a]
  exact div_self (ne_of_gt (by exact_mod_cast h.positive g : (0:ℝ) < F.height g))

theorem score_lt {f g : I} {k : Fin 3} (h : F.Certificate) (a : F.entry f g k < F.height g) :
    F.score g (F.v f k) < 1 := by
  unfold score v
  rw [cast_dot,div_lt_one (by exact_mod_cast h.positive g)]
  exact_mod_cast a

theorem expand_score (h : F.Certificate) (f g : I) (x : XYZ) :
    F.score g x = ∑ k, F.coeff f x k * F.score g (F.v f k) := by
  have hd : det (F.v f 0) (F.v f 1) (F.v f 2) ≠ 0 := by
    unfold v; rw [cast_det]; exact_mod_cast h.independent f
  rw [Fin.sum_univ_three]
  simp only [coeff,triple,Fin.isValue,ite_true,ite_false,show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,score]
  field_simp [hd,ne_of_gt (by exact_mod_cast h.positive g : (0:ℝ) < F.height g)]
  unfold det dot
  ring

theorem gap (h : F.Certificate) (f g : I) (x : XYZ) :
    F.score f x - F.score g x = ∑ k, F.coeff f x k * (1-F.score g (F.v f k)) := by
  conv_lhs => rw [expand_score h f f,expand_score h f g]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [score_eq h (h.own f k)]
  ring

theorem neighborGap (h : F.Certificate) (f : I) (k : Fin 3) (x : XYZ) :
    F.score f x - F.score (F.across f k) x =
      F.coeff f x k * (1 - F.score (F.across f k) (F.v f k)) := by
  rw [gap h]
  apply Finset.sum_eq_single k
  · intro j _ ne
    rw [score_eq h (h.boundary f k j ne)]; ring
  · simp

theorem mem_cone_iff_max (h : F.Certificate) (f : I) (x : XYZ) :
    x ∈ F.cone f ↔ ∀ g, F.score g x ≤ F.score f x := by
  constructor
  · intro hx g
    apply sub_nonneg.mp
    rw [gap h]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hx k) (sub_nonneg.mpr (score_ray h f g k)))
  · intro mx k
    have a := sub_nonneg.mpr (mx (F.across f k))
    rw [neighborGap h] at a
    exact nonneg_of_mul_nonneg_left a (sub_pos.mpr (score_lt h (h.opposite f k)))

theorem covers [Fintype I] [Nonempty I] (h : F.Certificate) (x : XYZ) :
    ∃ f, x ∈ F.cone f := by
  obtain ⟨f,_,hf⟩ := Finset.univ.exists_max_image (fun g => F.score g x) Finset.univ_nonempty
  exact ⟨f,(mem_cone_iff_max h f x).mpr (fun g => hf g (Finset.mem_univ g))⟩

/-- On a shared point every positive ray coefficient belongs to the other supporting plane. -/
theorem zero_of_shared {f g : I} {x : XYZ} (h : F.Certificate)
    (hf : x ∈ F.cone f) (hg : x ∈ F.cone g) {k : Fin 3}
    (strict : F.entry f g k < F.height g) : F.coeff f x k = 0 := by
  have a := (mem_cone_iff_max h f x).mp hf g
  have b := (mem_cone_iff_max h g x).mp hg f
  have total := gap h f g x
  have le := Finset.single_le_sum (f := fun j => F.coeff f x j * (1-F.score g (F.v f j)))
    (fun j _ => mul_nonneg (hf j) (sub_nonneg.mpr (score_ray h f g j))) (Finset.mem_univ k)
  rw [← total] at le
  have pos := sub_pos.mpr (score_lt h strict)
  exact le_antisymm (le_of_not_gt (fun hk => by linarith [mul_pos hk pos])) (hf k)

theorem crosses {f : I} {x : XYZ} (h : F.Certificate) (hf : x ∈ F.cone f) {k : Fin 3}
    (zero : F.coeff f x k = 0) : x ∈ F.cone (F.across f k) := by
  have e := neighborGap h f k x
  rw [zero,zero_mul,sub_eq_zero] at e
  exact (mem_cone_iff_max h _ x).mpr (fun g => e ▸ (mem_cone_iff_max h f x).mp hf g)

theorem coneClosed (h : F.Certificate) (f : I) : IsClosed (F.cone f) := by
  have rep : F.cone f = ⋂ g, {x | F.score g x ≤ F.score f x} := by
    ext x; simpa using mem_cone_iff_max h f x
  rw [rep]; apply isClosed_iInter; intro g
  apply isClosed_le <;> unfold score dot <;> fun_prop

end Data
end Census.SiteFan
