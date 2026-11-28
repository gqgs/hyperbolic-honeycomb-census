import FourCapPrimalEdges

/-! Recognize the three edge neighbors in each physical root cell from its
complete certified vertex table. The integer test is obtained by clearing
the denominator in the actual Klein metric. -/
namespace Census.FourCapPrimal
open Geometry Projective SiteSolids PrimalOrbit
set_option maxRecDepth 20000

private def edgeLength (q : Z4) : Prop :=
  64*((q 0)^2+(q 1)^2+(q 2)^2) = 9*(q 3)^2
private instance (q : Z4) : Decidable (edgeLength q) := inferInstanceAs (Decidable (_ = _))

private theorem length_necessary {p : Point} {q : Z4} (rep : Represents p q)
    (metric : coshSq origin p = 64) : edgeLength q := by
  have metric' : 1 / (1-7*p.val.dot p.val) = 64 := by simpa [coshSq,origin,V.dot] using metric
  have eq := (div_eq_iff (sub_pos.mpr p.property).ne').mp metric'
  have coord : 64*(p.val.x^2+p.val.y^2+p.val.z^2) = 9 := by unfold V.dot at eq; linarith
  have hx : p.val.x = (q 0:ℝ)/q 3 := rep.2 0
  have hy : p.val.y = (q 1:ℝ)/q 3 := rep.2 1
  have hz : p.val.z = (q 2:ℝ)/q 3 := rep.2 2
  rw [hx,hy,hz] at coord
  field_simp [show (q 3 : ℝ) ≠ 0 by exact_mod_cast rep.1.ne'] at coord
  unfold edgeLength
  rw [mul_comm (9 : Int)]
  exact_mod_cast coord

private def checkRow (f : Fin 56) := (rowKeys f).all fun k =>
  decide (edgeLength (alignedKey k) →
    ∃ j : Fin 3, samePlace (alignedKey k) (edgeKey (rayId f j)))
set_option maxHeartbeats 0 in
private theorem checkedRow (f : Fin 56) : checkRow f = true := by fin_cases f <;> decide +kernel

private theorem represents_of_same {p : Point} {q r : Z4} (rep : Represents p q)
    (same : samePlace q r) : Represents p r := by
  refine ⟨same.1,fun j => ?_⟩
  rw [rep.2]
  apply (div_eq_div_iff (by exact_mod_cast rep.1.ne') (by exact_mod_cast same.1.ne')).mpr
  exact_mod_cast same.2 j

theorem edge_in_cell {f : Fin 56} {p : Point} (hp : p ∈ seedSet f)
    (metric : coshSq origin p = 64) : ∃ j : Fin 3, p = neighbor (rayId f j) := by
  obtain ⟨k,hk,rep⟩ := (seedSet_iff p f).mp hp
  obtain ⟨j,sim⟩ := (of_decide_eq_true (List.all_eq_true.mp (checkedRow f) k hk))
    (length_necessary rep metric)
  exact ⟨j,represents_unique (represents_of_same rep sim) (neighborRep _)⟩

theorem neighbor_injective : Function.Injective neighbor := by
  have uniq : ∀ a b : Fin 30, linkRay a = linkRay b → a=b := by decide +kernel
  intro a b eq
  have coord (u v : Int) (h : -(u:ℝ)/24 = -(v:ℝ)/24) : u=v := by
    exact_mod_cast (show (u:ℝ) = (v:ℝ) by linarith)
  apply uniq
  exact Prod.ext (coord _ _ (congrArg (fun p : Point => p.val.x) eq))
    (Prod.ext (coord _ _ (congrArg (fun p : Point => p.val.y) eq))
      (coord _ _ (congrArg (fun p : Point => p.val.z) eq)))

set_option maxHeartbeats 0 in
theorem rayOccurs : ∀ a : Fin 30, ∃ (f : Fin 56) (j : Fin 3), rayId f j = a := by decide +kernel

#print axioms edge_in_cell
#print axioms neighbor_injective
end Census.FourCapPrimal
