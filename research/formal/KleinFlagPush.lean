import KleinFlagCoordinates

namespace Census.KleinFlagSimplex.Data
open Projective Geometry
open Set hiding prod

/-- Keep the homogeneous columns themselves in the developed frame. The
backward placement pulls the four affine tests back to its source. -/
def push (F : Data) (P : Placement) : Data :=
  ⟨fun j => imv P.forward (F.corners j),Projective.prod F.adj P.backward,F.factor*P.product⟩

private def diagonal (n : Int) : M4 := fun i j => if i=j then n else 0

private theorem assocM (a b c : M4) :
    Projective.prod (Projective.prod a b) c = Projective.prod a (Projective.prod b c) := by
  funext i j
  unfold Projective.prod
  simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private theorem cancel_pair (a b c d : M4) (m n : Int)
    (bc : ∀ i j, Projective.prod b c i j = if i=j then m else 0)
    (ad : ∀ i j, Projective.prod a d i j = if i=j then n else 0) (i j : Fin 4) :
    Projective.prod (Projective.prod a b) (Projective.prod c d) i j =
       if i=j then n*m else 0 := by
  have eq : Projective.prod b c = diagonal m := funext fun u => funext fun v => bc u v
  have dm : Projective.prod (diagonal m) d = fun u v => m*d u v := by
    funext u v; simp [Projective.prod,diagonal,ite_mul]
  rw [assocM,← assocM b c d,eq,dm]
  have sc : Projective.prod a (fun u v => m*d u v) i j = m*Projective.prod a d i j := by
    simp only [Projective.prod,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [sc,ad]; split <;> ring

private theorem push_mv (F : Data) (h : F.Valid) (P : Placement) (j i : Fin 4) :
    mv P.forward (hom (F.point h j).val) i =
    (imv P.forward (F.corners j) i:ℝ)/F.corners j 3 := by
  rw [F.point_hom h]
  simp [mv,imv,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

private theorem push_future (F : Data) (h : F.Valid) {P : Placement} (v : P.Valid) (j : Fin 4) :
    0 < (F.push P).corners j 3 := by
  have t := time_pos v.forwardSim (F.point h j)
  rw [push_mv] at t
  exact_mod_cast (div_pos_iff_of_pos_right (show 0 < (F.corners j 3:ℝ) by exact_mod_cast h.future j)).mp t

private theorem moved_hom (F : Data) (h : F.Valid) {P : Placement} (v : P.Valid) (j i : Fin 4) :
    hom ((P.motion v).toEquiv (F.point h j)).val i =
    ((F.push P).corners j i:ℝ)/(F.push P).corners j 3 := by
  change hom (act v.forwardSim (F.point h j)).val i = _
  rw [act_hom]
  simp only [F.push_mv h,push,div_div_div_cancel_right₀ (show (F.corners j 3:ℝ) ≠ 0 by exact_mod_cast (h.future j).ne')]

/-- Future-pointing inverse placements necessarily have a positive product
scalar, as witnessed by the time coordinate at the origin. -/
theorem product_positive {P : Placement} (v : P.Valid) : 0 < P.product := by
  let x := origin
  let d := mv P.forward (hom x.val) 3
  have hd : 0 < d := time_pos v.forwardSim x
  have normalized (k : Fin 4) : mv P.backward (hom (act v.forwardSim x).val) k =
      mv P.backward (mv P.forward (hom x.val)) k / d := by
    rw [act_hom]; unfold mv
    simp [d,div_eq_mul_inv,Finset.sum_mul,mul_assoc]; rfl
  have hp := time_pos v.backwardSim (act v.forwardSim x)
  rw [normalized,compose_mv v.left] at hp
  change 0 < (P.product:ℝ)*1/d at hp
  rw [mul_one] at hp
  exact_mod_cast (div_pos_iff_of_pos_right hd).mp hp

theorem push_valid (F : Data) (h : F.Valid) {P : Placement} (v : P.Valid) (positive : 0 < P.product) :
    (F.push P).Valid := by
  refine ⟨F.push_future h v,?_,mul_pos h.positive positive,?_,?_⟩
  · intro j
    let p := (P.motion v).toEquiv (F.point h j)
    let q := (F.push P).corners j
    have pos : 0 < (q 3:ℝ) := by exact_mod_cast F.push_future h v j
    have material := p.property
    change 7*(p.val.x*p.val.x+p.val.y*p.val.y+p.val.z*p.val.z)<1 at material
    have x : p.val.x = (q 0:ℝ)/q 3 := F.moved_hom h v j 0
    have y : p.val.y = (q 1:ℝ)/q 3 := F.moved_hom h v j 1
    have z : p.val.z = (q 2:ℝ)/q 3 := F.moved_hom h v j 2
    rw [x,y,z] at material
    field_simp [pos.ne'] at material
    exact_mod_cast (show 7*((q 0:ℝ)^2+(q 1:ℝ)^2+(q 2:ℝ)^2)<(q 3:ℝ)^2 by nlinarith only [material])
  · exact cancel_pair F.adj P.backward P.forward F.W P.product F.factor v.left h.left
  · intro i j
    have e := cancel_pair P.forward F.W F.adj P.backward F.factor P.product h.right v.right i j
    simpa only [mul_comm P.product F.factor] using e

theorem push_point (F : Data) (h : F.Valid) {P : Placement} (v : P.Valid) (hp : 0 < P.product) (j : Fin 4) :
    (F.push P).point (F.push_valid h v hp) j = (P.motion v).toEquiv (F.point h j) := by
  symm; apply F.map_point h (F.push_valid h v hp) v
  intro k; rfl

theorem push_body (F : Data) (h : F.Valid) {P : Placement} (v : P.Valid) (hp : 0 < P.product) :
    (F.push P).body = (P.motion v).toEquiv '' F.body :=
  (F.image_body h (F.push_valid h v hp) v (fun j => (F.push_point h v hp j).symm)).symm

theorem push_panel (F : Data) (h : F.Valid) {P : Placement} (v : P.Valid) (hp : 0 < P.product) (r : Fin 4) :
    (F.push P).panel r = (P.motion v).toEquiv '' F.panel r :=
  (F.image_panel h (F.push_valid h v hp) v r (fun j _ => (F.push_point h v hp j).symm)).symm

#print axioms push_valid
#print axioms push_panel
end Census.KleinFlagSimplex.Data
