import GeometricVertexFanScreen

namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Set Filter Topology
variable {X : Tiling} {o y : Point}

private theorem flag_open (u : AtSite X.val o) : IsOpen (openFlag u) := by
  have id : openFlag u={v | 0<(edgeBasis u.val).coord 1 v} ∩ {v | 0<(edgeBasis u.val).coord 2 v} := by
    ext v; constructor
    · exact fun h => ⟨h 1 (by decide),h 2 (by decide)⟩
    · intro h k ne; fin_cases k <;> first | exact (ne rfl).elim | exact h.1 | exact h.2
  rw [id]
  exact (isOpen_lt continuous_const ((edgeBasis u.val).coord 1).continuous_of_finiteDimensional).inter
    (isOpen_lt continuous_const ((edgeBasis u.val).coord 2).continuous_of_finiteDimensional)

theorem wall_free (r u : Mark (X:=X) (o:=o) (y:=y)) : spaceBasis r 1∉openFlag u.val := by
  intro hit
  let A := spaceBasis r 1; let B := spaceBasis r 2
  have zero : (spaceBasis r).coord 2 A=0 := by
    change (spaceBasis r).repr (spaceBasis r 1) 2=0; rw [Module.Basis.repr_self_apply,if_neg (by decide : (1:Fin 3)≠2)]
  have ne : r≠u := by
    rintro rfl
    exact (lt_irrefl 0) (zero ▸ hit 2 (by decide))
  have ct : Continuous (fun z : ℝ => A+z • B) := by fun_prop
  have n : (fun z : ℝ => A+z • B) ⁻¹' openFlag u.val∈𝓝 (0:ℝ) := ct.continuousAt
    (by simpa using (flag_open u.val).mem_nhds hit)
  obtain ⟨d,dp,sub⟩ := Metric.mem_nhds_iff.mp n
  let z := d/2
  have zp : 0<z := half_pos dp
  have ur : A+z • B∈openFlag u.val := sub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos zp]; dsimp [z]; linarith)
  have rr : A+z • B∈openFlag r.val := by
    intro k ne
    change 0<(spaceBasis r).coord k (A+z • B)
    rw [map_add,map_smul]
    change 0<(spaceBasis r).repr (spaceBasis r 1) k+z*(spaceBasis r).repr (spaceBasis r 2) k
    rw [Module.Basis.repr_self_apply,Module.Basis.repr_self_apply]
    fin_cases k <;> first | exact (ne rfl).elim | simpa using zp | norm_num
  exact Set.disjoint_left.mp (oriented_disjoint ne) rr ur

theorem degree_le_nine (r : Mark (X:=X) (o:=o) (y:=y)) : Nat.card (OrientedAt X o y)≤9 := by
  classical
  let pick (u : OrientedAt X o y) := (grid_in_sector r u).choose
  have detects (u : OrientedAt X o y) := (grid_in_sector r u).choose_spec
  let lift (i : Fin 10) := (screen_onto r (grid i)).choose
  have eval (i : Fin 10) : screen r (lift i)=grid i := (screen_onto r (grid i)).choose_spec
  have hit (u : OrientedAt X o y) : lift (pick u)∈openFlag u.val := by
    apply (openFlag_det r u _).mpr
    rw [eval]; exact detects u
  have avoids (u : OrientedAt X o y) : pick u≠0 := by
    intro eq
    have h := detects u
    change 0<det2 _ (grid (pick u)) ∧ 0<det2 (grid (pick u)) _ at h
    rw [eq] at h
    let d := 81-dot (column r 0) (column r 1)^2
    have dp : 0<d := referenceD r
    have wall : spaceBasis r 1∈openFlag u.val := by
      apply (openFlag_det r u _).mpr
      change 0<det2 _ (ray r r 1) ∧ 0<det2 (ray r r 1) _
      rw [ray_start]
      change 0<det2 _ (d,0) ∧ 0<det2 (d,0) _
      change 0<det2 _ (100,0) ∧ 0<det2 (100,0) _ at h
      simp [det2] at h ⊢
      constructor
      · nlinarith only [mul_pos (show 0< -(ray r u 1).2 by linarith only [h.1]) dp]
      · nlinarith only [mul_pos dp (show 0<(ray r u 2).2 by linarith only [h.2])]
    exact wall_free r u wall
  let ix (u : OrientedAt X o y) : Fin 9 := (pick u).pred (avoids u)
  have inj : Function.Injective ix := by
    intro u v eq
    by_contra ne
    have ind : pick u=pick v := by
      have k := congrArg Fin.succ eq
      simpa only [ix,Fin.succ_pred] using k
    exact Set.disjoint_left.mp (oriented_disjoint ne) (hit u) (ind.symm ▸ hit v)
  simpa using Nat.card_le_card_of_injective ix inj

#print axioms degree_le_nine
end Census.Geometry.Recovery.SiteSphere.VertexFan
