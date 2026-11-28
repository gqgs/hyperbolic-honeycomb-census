import GeometricLocalFanMetric

namespace Census.Geometry.Recovery.SiteSphere.FanRecognition
open Census.LocalFanTrace Machine
variable {X : Tiling} {o : Point} {F : Triple→Triple}

private theorem cycled {z : Fin 3→Triple} (hit : Occupied X o F (z 0) (z 1) (z 2)) (s : Fin 3) :
    Occupied X o F (z s) (z (Metric.rot s)) (z (Metric.rot (Metric.rot s))) := by
  fin_cases s
  · exact hit
  · exact cycle hit
  · exact cycle (cycle hit)

private theorem uncycle {z : Fin 3→Triple} (s : Fin 3)
    (hit : Occupied X o F (z s) (z (Metric.rot s)) (z (Metric.rot (Metric.rot s)))) :
    Occupied X o F (z 0) (z 1) (z 2) := by
  fin_cases s
  · exact hit
  · exact cycle (cycle hit)
  · exact cycle hit

private theorem pos_cycle (z : Fin 3→Triple) (s : Fin 3) :
    triple (z s) (z (Metric.rot s)) (z (Metric.rot (Metric.rot s)))=triple (z 0) (z 1) (z 2) := by
  have rot (a b c : Triple) : triple b c a=triple a b c := by simp [triple,cross,dot]; ring
  fin_cases s
  · rfl
  · exact rot .. 
  · exact (rot _ _ _).trans (rot (z 0) (z 1) (z 2))

theorem geometric_dot (p : Nat→Metric.Z) (a b : Nat) (g : Int) :
    dot (point p a) (point p b)=(g:ℝ) ↔ Metric.dot (p a) (p b)=g*Metric.scale^2 := by
  rw [dot_scaled,div_eq_iff (by norm_num [Metric.scale])]
  norm_cast

theorem present_iff {d : Data} {p : Nat→Metric.Z} {i : Nat} :
    VertexFan.Trace.Hit d (point p) F X o i ↔
    Occupied X o F (coord d p i 0) (coord d p i 1) (coord d p i 2) := by
  constructor
  · rintro ⟨f,eq⟩; exact ⟨f,eq 0,eq 1,eq 2⟩
  · rintro ⟨f,a,b,c⟩; exact ⟨f,by intro s; fin_cases s <;> assumption⟩

private theorem type_profile (t : Fin 7) :
    (gval t 0 1,gval t 0 2,gval t 1 2)∈Metric.profiles ∧ 0<81-(gval t 0 1)^2 := by
  revert t; decide +kernel

/-- An actual face on the source side of any numerically checked wall
forces one of its listed candidate faces to occur in the same tiling. -/
theorem wall_real {d : Data} {p count n r} (face : ∀ i, i<n → Metric.checkFace p count d i=true)
    (bound : Metric.checkWall p d n r=true) (orth : ∀ u v, dot (F u) (F v)=dot u v)
    (atSource : VertexFan.Trace.Hit d (point p) F X o (d.wall r).source) :
    ∃ j∈(d.wall r).options, j<n ∧ VertexFan.Trace.Hit d (point p) F X o j := by
  let w := d.wall r
  let old := d.face w.source
  have h := bound
  simp only [Metric.checkWall,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true,
    List.mem_finRange,true_and] at h
  obtain ⟨⟨hi,s,hs⟩,all⟩ := h
  obtain ⟨sr,st⟩ : Metric.slot old s=w.b ∧ Metric.slot old (Metric.rot s)=w.a := by
    simpa [Metric.starts] using hs
  let a := point p w.a
  let b := point p w.b
  let c := coord d p w.source (Metric.rot (Metric.rot s))
  have hit := cycled (present_iff.mp atSource) s
  change Occupied X o F (point p (Metric.slot old s)) (point p (Metric.slot old (Metric.rot s))) c at hit
  rw [sr,st] at hit
  have back : 0<triple b a c := by
    have positive := (pos_cycle (coord d p w.source) s).symm ▸ row_positive (face w.source hi)
    change 0<triple (point p (Metric.slot old s)) (point p (Metric.slot old (Metric.rot s))) c at positive
    rwa [sr,st] at positive
  have neg : triple a b c<0 := by
    have law : triple a b c= -triple b a c := by simp [triple,cross,dot]; ring
    rw [law]; exact neg_neg_of_pos back
  obtain ⟨f,fa,fb,side⟩ := across orth (swap hit) neg
  change F (xyz3 f.val 0)=a at fa
  change F (xyz3 f.val 1)=b at fb
  let t := flagType f.val
  let z := F (xyz3 f.val 2)
  have ab : dot a b=(gval t 0 1:ℝ) := by rw [←fa,←fb,orth,xyz_dot]
  have az : dot a z=(gval t 0 2:ℝ) := by rw [←fa]; exact (orth _ _).trans (xyz_dot ..)
  have bz : dot b z=(gval t 1 2:ℝ) := by rw [←fb]; exact (orth _ _).trans (xyz_dot ..)
  have qa := all _ (type_profile t).1
  have g := (geometric_dot p w.a w.b _).mp ab
  change Metric.dot (p (d.wall r).a) (p (d.wall r).b)=_ at g
  simp [g,List.any_eq_true] at qa
  obtain ⟨j,jmem,hj,u,⟨edge,one⟩,two⟩ := qa
  let new := d.face j
  obtain ⟨nu,nv⟩ : Metric.slot new u=w.a ∧ Metric.slot new (Metric.rot u)=w.b := by
    simpa [Metric.starts] using edge
  let third := Metric.rot (Metric.rot u)
  let yt := Metric.slot new third
  let y := point p yt
  have sy : 0<triple a b y := by
    have real := (pos_cycle (coord d p j) u).symm ▸ row_positive (face j hj)
    change 0<triple (point p (Metric.slot new u)) (point p (Metric.slot new (Metric.rot u))) y at real
    rwa [nu,nv] at real
  have nz : 0<dot a a*dot b b-(dot a b)^2 := by
    rw [←fa,←fb,orth,orth,orth,xyz_norm,xyz_norm,xyz_dot]
    change 0<9*9-(gval t 0 1:ℝ)^2
    exact_mod_cast (type_profile t).2
  have yz : z=y := unique_third nz (az.trans ((geometric_dot p w.a yt _).mpr one).symm)
    (bz.trans ((geometric_dot p w.b yt _).mpr two).symm)
    (((orth _ _).trans (xyz_norm f.val 2)).trans (row_norm (face j hj) third).symm) side sy
  refine ⟨j,jmem,hj,present_iff.mpr (uncycle u ?_)⟩
  change Occupied X o F (point p (Metric.slot new u)) (point p (Metric.slot new (Metric.rot u))) y
  rw [nu,nv]
  exact ⟨f,fa,fb,yz⟩

#print axioms wall_real
end Census.Geometry.Recovery.SiteSphere.FanRecognition
