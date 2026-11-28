import GeometricConeData
namespace Census.Geometry.Recovery.Machine
open Set Edge ConeData
private theorem algebra (u v w d : Z3) (m : Z3 → ℝ) (lin : ∀ q : Z3, m q =
    (q.1:ℝ)*m (1,0,0)+(q.2.1:ℝ)*m (0,1,0)+(q.2.2:ℝ)*m (0,0,1)) :
    (det u v w:ℝ)*m d=(det d v w:ℝ)*m u+(det u d w:ℝ)*m v+(det u v d:ℝ)*m w := by
  rw [lin d,lin u,lin v,lin w]
  push_cast [det]
  ring

private theorem relation (v : Z3 → ℝ) (lin : ∀ q : Z3, v q =
    (q.1:ℝ)*v (1,0,0) + (q.2.1:ℝ)*v (0,1,0) + (q.2.2:ℝ)*v (0,0,1))
    (w : Row) (z : Z3) :
    ((orient w : ℝ)^2)*(v z-v w.root) =
      (weight w z 0:ℝ)*(v w.first-v w.root)+(weight w z 1:ℝ)*(v w.second-v w.root)+
      (weight w z 2:ℝ)*(v w.third-v w.root) := by
  have sub_lin (s : Z3) : v (sub s w.root)=v s-v w.root := by
    rw [lin (sub _ _),lin s,lin w.root]
    push_cast [sub]; ring
  let u := axis w 0
  let y := axis w 1
  let q := axis w 2
  let d := sub z w.root
  have ident := algebra u y q d v lin
  change ((orient w : ℝ)^2)*_ =
    ((orient w*det d y q:Int):ℝ)*_ + ((orient w*det u d q:Int):ℝ)*_ + ((orient w*det u y d:Int):ℝ)*_
  rw [←sub_lin z,←sub_lin w.first,←sub_lin w.second,←sub_lin w.third]
  change ((det u y q:ℝ)^2)*v d = ((det u y q * det d y q:Int):ℝ)*v u+
    ((det u y q*det u d q:Int):ℝ)*v y+((det u y q*det u y d:Int):ℝ)*v q
  push_cast
  linear_combination (det u y q:ℝ)*ident

theorem two_active {k : Kind} {w : Row} (row : valid k w) {n : V} {z : Z3} (hz : z∈sites k)
    (bound : ∀ p ∈ sites k, n.dot (coord k p)≤n.dot (coord k w.root))
    (same : n.dot (coord k z)=n.dot (coord k w.root)) (nz : z≠w.root) (non : z∉Edge.around k w.root) :
    ∃ i j : Fin 3, i≠j ∧ n.dot (coord k (ray w i))=n.dot (coord k w.root) ∧
      n.dot (coord k (ray w j))=n.dot (coord k w.root) := by
  obtain ⟨pos,cases⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (cones k) w (mem_rows.mpr row)) z hz)
  obtain ⟨i,j,ne,hi,hj⟩ := (cases.resolve_left nz).resolve_left non
  let v (q : Z3) := n.dot (coord k q)
  have linear (q : Z3) : v q=(q.1:ℝ)*v (1,0,0)+(q.2.1:ℝ)*v (0,1,0)+(q.2.2:ℝ)*v (0,0,1) := by
    simp [v,V.dot,coord]; ring
  have line := relation v linear w z
  rw [show v z=v w.root from same,sub_self,mul_zero] at line
  let term (i : Fin 3) := (weight w z i:ℝ)*(v (ray w i)-v w.root)
  have le (r : Fin 3) : term r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (by exact_mod_cast pos r) (sub_nonpos.mpr (bound _ (List.mem_filter.mp (row.2.1 r)).1))
  change 0=term 0+term 1+term 2 at line
  have zero (r : Fin 3) : term r=0 := by
    have a : term 0=0 := by linarith only [line,le 0,le 1,le 2]
    have b : term 1=0 := by linarith only [line,le 0,le 1,le 2]
    have c : term 2=0 := by linarith only [line,le 0,le 1,le 2]
    fin_cases r <;> assumption
  have on (r : Fin 3) (h : 0<weight w z r) : v (ray w r)=v w.root :=
    sub_eq_zero.mp ((mul_eq_zero.mp (zero r)).resolve_left (by exact_mod_cast h.ne'))
  exact ⟨i,j,ne,on i hi,on j hj⟩

#print axioms two_active
end Census.Geometry.Recovery.Machine
