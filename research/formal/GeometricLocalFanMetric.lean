import LocalFanStatic
import GeometricLocalFanDictionary
import GeometricLocalFanWall
import Mathlib.Algebra.BigOperators.Fin

namespace Census.Geometry.Recovery.SiteSphere.FanRecognition
open Census.LocalFanTrace


noncomputable def point (p : Nat→Metric.Z) (i : Nat) : Triple :=
  let z := p i
  (z.1/Metric.scale,z.2.1/Metric.scale,z.2.2/Metric.scale)

theorem dot_scaled (p : Nat→Metric.Z) (a b : Nat) : dot (point p a) (point p b) =
    (Metric.dot (p a) (p b):ℝ)/(Metric.scale:ℝ)^2 := by
  simp [point,dot,Metric.dot,Metric.scale]; ring

theorem vol_scaled (p : Nat→Metric.Z) (a b c : Nat) : triple (point p a) (point p b) (point p c)=
    (Metric.vol (p a) (p b) (p c):ℝ)/(Metric.scale:ℝ)^3 := by
  simp [point,triple,cross,dot,Metric.vol,Metric.scale]; ring

noncomputable def coord (d : Data) (p : Nat→Metric.Z) (i : Nat) := VertexFan.Trace.coords d (point p) i

private theorem source_info {p dec d i} (h : Metric.checkFace p dec d i=true) :
    (((dec (Metric.score p (d.face i))=i ∧ 0<Metric.vol (p (d.face i).a) (p (d.face i).b) (p (d.face i).c)) ∧
    (d.face i).shape=VertexFan.Trace.stockCode (d.face i).u) ∧
    ∀ s : Fin 3, Metric.dot (p (Metric.slot (d.face i) s)) (p (Metric.slot (d.face i) s))=9*Metric.scale^2 ∧
      ∃ j : Fin 5, Metric.label (d.face i) s=j.val ∧ Metric.corners p (d.face i) s=Metric.times (Metric.native j)) := by
  simpa [Metric.checkFace,VertexFan.Trace.stockCode,List.all_eq_true,List.any_eq_true] using h

theorem row_positive {p dec d i} (h : Metric.checkFace p dec d i=true) :
    0<triple (coord d p i 0) (coord d p i 1) (coord d p i 2) := by
  change 0<triple (point p _) (point p _) (point p _)
  rw [vol_scaled]
  exact div_pos (by exact_mod_cast (source_info h).1.1.2) (by norm_num [Metric.scale])

theorem row_norm {p dec d i} (h : Metric.checkFace p dec d i=true) (s : Fin 3) :
    dot (coord d p i s) (coord d p i s)=9 := by
  change dot (point p _) (point p _)=9
  rw [dot_scaled,((source_info h).2 s).1]; norm_num [Metric.scale]

private theorem coord_inj {p dec d i} (hit : Metric.checkFace p dec d i=true) : Function.Injective (coord d p i) := by
  let z := coord d p i
  have pos : 0<triple (z 0) (z 1) (z 2) := row_positive hit
  have ab : z 0 ≠ z 1 := by intro e; rw [e] at pos; simp [triple,cross,dot] at pos <;> linarith
  have ac : z 0 ≠ z 2 := by intro e; rw [e] at pos; unfold triple cross dot at pos; linarith only [pos]
  have bc : z 1 ≠ z 2 := by intro e; rw [e] at pos; unfold triple cross dot at pos; linarith only [pos]
  change Function.Injective z
  intro s t eq
  fin_cases s <;> fin_cases t <;> first | rfl | exact (ab eq).elim | exact (ac eq).elim | exact (bc eq).elim | exact (ab eq.symm).elim | exact (ac eq.symm).elim | exact (bc eq.symm).elim

private noncomputable def scalar (a : Triple) : ℝ := ((Metric.scale:ℝ)*(a.1+100000*a.2.1+10000000000*a.2.2))^3
private theorem scalar_point (p : Nat→Metric.Z) (i : Nat) : scalar (point p i) = ((Metric.linear (p i))^3:Int) := by
  simp [scalar,point,Metric.linear,Metric.scale]; ring
private theorem scalar_sum (d : Data) (p : Nat→Metric.Z) (i : Nat) :
    (∑ s : Fin 3, scalar (coord d p i s))=(Metric.score p (d.face i):ℝ) := by
  rw [Fin.sum_univ_three]
  change scalar (point p (d.face i).a)+scalar (point p (d.face i).b)+scalar (point p (d.face i).c)=_
  simp [scalar_point,Metric.score]

private theorem score_eq (d : Data) (p : Nat→Metric.Z) {i j} (hi : Function.Injective (coord d p i))
    (hj : Function.Injective (coord d p j)) (e : Set.range (coord d p i)=Set.range (coord d p j)) :
    Metric.score p (d.face i)=Metric.score p (d.face j) := by
  classical
  have img : Finset.univ.image (coord d p i)=Finset.univ.image (coord d p j) := by
    ext z
    simpa [Set.mem_range] using Set.ext_iff.mp e z
  have sums := congrArg (fun S : Finset Triple => ∑ z ∈ S,scalar z) img
  simp only [Finset.sum_image (fun _ _ _ _ eq => hi eq),Finset.sum_image (fun _ _ _ _ eq => hj eq),scalar_sum] at sums
  exact_mod_cast sums

private theorem key_scaled {d : Data} {p : Nat→Metric.Z} {i : Nat} {s : Fin 3} {j : Fin 5}
    (e : Metric.corners p (d.face i) s=Metric.times (Metric.native j)) : VertexFan.Trace.readKey (coord d p i) s=VertexFan.Trace.keyReal j := by
  let f := d.face i
  let z (t : Fin 3) := Metric.slot f ((Equiv.swap 0 s) t)
  change Metric.key (Metric.dot (p (z 0)) (p (z 1))) (Metric.dot (p (z 0)) (p (z 2))) (Metric.dot (p (z 1)) (p (z 2)))=Metric.times (Metric.native j) at e
  have A := congrArg Prod.fst e
  have B := congrArg (fun v : Metric.Z => v.2.1) e
  have C := congrArg (fun v : Metric.Z => v.2.2) e
  change (min (dot (point p (z 0)) (point p (z 1))) (dot (point p (z 0)) (point p (z 2))),
      max (dot (point p (z 0)) (point p (z 1))) (dot (point p (z 0)) (point p (z 2))),
      dot (point p (z 1)) (point p (z 2)))=_
  have pos : (0:ℝ)≤(Metric.scale:ℝ)^2 := sq_nonneg _
  simp only [dot_scaled,min_div_div_right pos,max_div_div_right pos,←Int.cast_min,←Int.cast_max]
  change min _ _ = _ at A
  change max _ _ = _ at B
  change Metric.dot _ _ = _ at C
  rw [A,B,C]
  have keys : Metric.native j=VertexFan.keys j := by fin_cases j <;> rfl
  simp only [Metric.times,keys,VertexFan.Trace.keyReal,Int.cast_mul,Int.cast_pow]
  norm_num [Metric.scale]

theorem dictionary {d : Data} {p dec n} (checks : ∀ i, i<n → Metric.checkFace p dec d i=true) :
    VertexFan.Trace.Dictionary d n (point p) := by
  constructor
  · intro i hi j hj eq
    have same := score_eq d p (coord_inj (checks i hi)) (coord_inj (checks j hj)) eq
    exact ((source_info (checks i hi)).1.1.1).symm.trans ((congrArg dec same).trans (source_info (checks j hj)).1.1.1)
  · intro i hi s t eq
    exact coord_inj (checks i hi) (congrArg (point p) eq)
  · intro i hi; exact (source_info (checks i hi)).1.2
  · intro i hi s
    obtain ⟨j,eq,h⟩ := ((source_info (checks i hi)).2 s).2
    exact ⟨j,eq,key_scaled h⟩
#print axioms dictionary
end Census.Geometry.Recovery.SiteSphere.FanRecognition
