import ResidueFanFourCap
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact orders of the eight geometric corner groups. A single rational
point separates the rows. Its image is tested by the rational functional
x+4y+16z, using cross-products before dehomogenization. -/
namespace Census.FourCap.CornerTable
open Geometry Projective Set
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def tableSize (c : Fin 8) : Nat := if c = 1 ∨ c = 5 then 8 else 24
theorem size_pos (c) : 0 < tableSize c := by unfold tableSize; split <;> decide
theorem size_le (c) : tableSize c ≤ 24 := by unfold tableSize; split <;> decide

private def embed (c : Fin 8) (a : Fin (tableSize c)) : Fin 24 := ⟨a.val,a.isLt.trans_le (size_le c)⟩
private def compactIndex (c : Fin 8) (a : Fin 24) : Fin (tableSize c) :=
  if h : a.val < tableSize c then ⟨a.val,h⟩ else ⟨0,size_pos c⟩

private theorem compactWord (c : Fin 8) (a : Fin 24) :
    (entry c (embed c (compactIndex c a))).word = (entry c a).word := by
  fin_cases c <;> fin_cases a <;> decide +kernel

private def sample (j : Fin 4) : Int := four 2 1 0 20 j
private def coord (c : Fin 8) (a : Fin 24) (i : Fin 4) : Int :=
  ∑ j, (entry c a).mat i j * sample j
private def score (c : Fin 8) (a : Fin 24) := coord c a 0 + 4 * coord c a 1 + 16 * coord c a 2

private def separates (c : Fin 8) (a : Fin 24) : Bool :=
  decide (∀ b : Fin 24, a.val < tableSize c → b.val < tableSize c →
    score c a * coord c b 3 = score c b * coord c a 3 → a = b)

private theorem separates_ok (c : Fin 8) (a : Fin 24) : separates c a = true := by
  fin_cases c <;> fin_cases a <;> decide +kernel

private noncomputable def probe : Point := ⟨⟨1/10,1/20,0⟩,by norm_num [V.dot]⟩
private theorem sample_hom (j : Fin 4) : (sample j : ℝ) = 20 * hom probe.val j := by
  fin_cases j <;> norm_num [probe,sample,hom,four]

private theorem sample_lift (c a) :
    ∃ t : ℝ, ∀ i, (coord c a i : ℝ) = t * hom (repr c a probe).val i := by
  obtain ⟨t,_,eq⟩ := lifts_repr c a probe
  refine ⟨20 * t,?_⟩
  intro i
  calc
    (coord c a i : ℝ) = 20 * mv (entry c a).mat (hom probe.val) i := by
      simp only [coord,Int.cast_sum,Int.cast_mul,sample_hom,mv,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by rw [eq]; ring

private theorem separates_repr (c : Fin 8) (a b : Fin 24)
    (ha : a.val < tableSize c) (hb : b.val < tableSize c) (eq : repr c a = repr c b) : a = b := by
  apply of_decide_eq_true (separates_ok c a) b ha hb
  obtain ⟨s,sa⟩ := sample_lift c a
  obtain ⟨t,sb⟩ := sample_lift c b
  rw [eq] at sa
  have test : (score c a : ℝ) * (coord c b 3 : ℝ) = (score c b : ℝ) * (coord c a 3 : ℝ) := by
    simp only [score,Int.cast_add,Int.cast_mul,Int.cast_ofNat,sa,sb]
    ring
  exact_mod_cast test

/-- Generated inside the actual permutations of the Klein ball. -/
noncomputable def cornerGroup (c : Fin 8) : Subgroup (Equiv.Perm Point) :=
  Subgroup.closure (Set.range (fun k => refl (cornerWalls c k)))

private theorem word_mem (c : Fin 8) (ws : List (Fin 3)) : (wordMotion c ws).toEquiv ∈ cornerGroup c := by
  induction ws with
  | nil => exact (cornerGroup c).one_mem
  | cons k w ih =>
    exact (cornerGroup c).mul_mem (Subgroup.subset_closure ⟨k,rfl⟩) ih

private noncomputable def label (c : Fin 8) (a : Fin (tableSize c)) : cornerGroup c :=
  ⟨repr c (embed c a),word_mem c _⟩

theorem corner_order (c : Fin 8) : Nat.card (cornerGroup c) = tableSize c := by
  have inj : Function.Injective (label c) := by
    intro a b eq
    have same := separates_repr c (embed c a) (embed c b) a.isLt b.isLt (congrArg Subtype.val eq)
    exact Fin.ext (congrArg (fun z : Fin 24 => z.val) same)
  have surj : Function.Surjective (label c) := by
    intro g
    obtain ⟨a,eq⟩ := ResidueFan.enumeratedClosure _ (repr c) ⟨0,by rw [repr,start_ok]; rfl⟩
      (fun k => mirror_involutive _) (fun k a => ⟨_,repr_next c a k⟩) g.property
    refine ⟨compactIndex c a,Subtype.ext ?_⟩
    change (wordMotion c _).toEquiv = g.val
    rw [compactWord]; exact eq
  simpa using (Nat.card_congr (Equiv.ofBijective (label c) ⟨inj,surj⟩)).symm

theorem cornerGroup_eq (c : Fin 8) : cornerGroup c = residue (cornerPoint c) := by
  apply congrArg Subgroup.closure
  ext g
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨cornerWalls c k,(corner_incidence _ c).mpr ⟨_,rfl⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨k,rfl⟩ := (corner_incidence i c).mp hi
    exact ⟨k,rfl⟩

theorem geometric_corner_orders (c : Fin 8) :
    Nat.card (residue (cornerPoint c)) = ![24,8,24,24,24,8,24,24] c := by
  rw [← cornerGroup_eq, corner_order]
  fin_cases c <;> decide

#print axioms geometric_corner_orders
end Census.FourCap.CornerTable
