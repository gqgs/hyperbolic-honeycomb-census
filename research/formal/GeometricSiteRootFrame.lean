import GeometricSiteContinuation

/-! A genuine orthogonal placement of any actual tetrahedral root triangle
into the rational reference coordinates of the local search. -/
namespace Census.Geometry.Recovery.SiteSphere
open Machine
def dotL (x : Triple) : Triple →ₗ[ℝ] ℝ where
  toFun y := dot x y
  map_add' u v := by simp [dot]; ring
  map_smul' c v := by simp [dot]; ring

def canonical (i : Fin 3) : Triple := ![(1,2,2),(2,1,2),(2,2,1)] i
private theorem dot_comm (x y : Triple) : dot x y=dot y x := by simp [dot]; ring

noncomputable def registerFrame {Y : Family} (f : Geometry.Flag Y) : Triple →ₗ[ℝ] Triple :=
  let A := dotL (xyz3 f 0)
  let B := dotL (xyz3 f 1)
  let C := dotL (xyz3 f 2)
  let D := (2/5:ℝ) • (A+B+C)
  (D-A).prod ((D-B).prod (D-C))

private theorem tetra_gram {Y : Family} {f : Geometry.Flag Y} (h : f.kind=.tetra) (i j : Fin 3) :
    dot (xyz3 f i) (xyz3 f j)=if i=j then 9 else 8 := by
  have tab : ∀ t : Fin 7, threeTypes .tetra t=true → ∀ i j : Fin 3, gval t i j=if i=j then 9 else 8 := by decide +kernel
  rw [xyz_dot,tab _ (h ▸ triangle_metric f)]
  split <;> norm_num

theorem register_at_root {Y : Family} (f : Geometry.Flag Y) (h : f.kind=.tetra) (i : Fin 3) :
    registerFrame f (xyz3 f i)=canonical i := by
  let g (j : Fin 3) := dot (xyz3 f j) (xyz3 f i)
  let s := 2/5*(g 0+g 1+g 2)
  change (s-g 0,s-g 1,s-g 2)=canonical i
  simp only [s,g,tetra_gram h]
  fin_cases i <;> norm_num [canonical,Fin.ext_iff]

private theorem observations {Y : Family} (f : Geometry.Flag Y) (A B : Triple →ₗ[ℝ] ℝ)
    (eq : ∀ i, A (xyz3 f i)=B (xyz3 f i)) : A=B := by
  let b := (edgeBasis f).map (roundEquiv f.x).toLinearEquiv
  apply b.ext
  intro i
  have row : xyz3 f i=(3:ℝ) • b i := by
    change (3:ℝ) • roundMap f.x (edgePoint f i).val=3 • roundEquiv f.x (edgeBasis f i)
    rw [edgeBasis_apply]
    rfl
  have h := eq i
  rw [row,map_smul,map_smul] at h
  exact (smul_right_inj (by norm_num : (3:ℝ)≠0)).mp h

theorem register_metric {Y : Family} (f : Geometry.Flag Y) (h : f.kind=.tetra) (x y : Triple) :
    dot (registerFrame f x) (registerFrame f y)=dot x y := by
  let F := registerFrame f
  have ij (i j : Fin 3) : dot (F (xyz3 f i)) (F (xyz3 f j))=dot (xyz3 f i) (xyz3 f j) := by
    change dot (registerFrame f _) (registerFrame f _)=_
    rw [register_at_root f h,register_at_root f h,tetra_gram h]
    fin_cases i <;> fin_cases j <;> norm_num [canonical,dot]
  have obs (i) := observations f ((dotL (F (xyz3 f i))).comp F) (dotL (xyz3 f i)) (ij i)
  have key := observations f ((dotL (F x)).comp F) (dotL x) (fun j => by
    change dot (F x) (F (xyz3 f j))=dot x (xyz3 f j)
    rw [dot_comm (F x),dot_comm x]
    exact LinearMap.congr_fun (obs j) x)
  exact LinearMap.congr_fun key y

theorem register_bijective {Y : Family} (f : Geometry.Flag Y) (h : f.kind=.tetra) :
    Function.Bijective (registerFrame f) := by
  have inj : Function.Injective (registerFrame f) := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v off
    have m := register_metric f h v v
    rw [off] at m
    have s : v.1*v.1+v.2.1*v.2.1+v.2.2*v.2.2=0 := by simpa [dot] using m.symm
    refine Prod.ext (by change v.1=0; nlinarith only [s,sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]) (Prod.ext ?_ ?_)
    · change v.2.1=0; nlinarith only [s,sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]
    · change v.2.2=0; nlinarith only [s,sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

#print axioms register_at_root
#print axioms register_metric
#print axioms register_bijective
end Census.Geometry.Recovery.SiteSphere
