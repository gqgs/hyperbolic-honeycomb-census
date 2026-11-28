import GeometricSphericalLink

/-! The exact positive/negative third-vertex continuation and the five
projected wedge rotations for arbitrary physical link faces. All coordinates
in this module use the external recognizer's sphere of radius three. -/
namespace Census.Geometry.Recovery.SiteSphere
open Machine
noncomputable def xyz3 {Y : Family} (f : Geometry.Flag Y) (i : Fin 3) : Triple :=
  (3:ℝ) • roundMap f.x (edgePoint f i).val

def gval (t : Fin 7) (i j : Fin 3) : Int := gramEntry t i j / 9
def detSize : Kind → Int
  | .tetra => 5
  | .truncatedTetra => 9
  | .truncatedOcta => 12

private theorem native : ∀ (t : Fin 7) (i j : Fin 3), 9*gval t i j=gramEntry t i j ∧
    (i=j → gval t i j=9) := by decide +kernel

theorem xyz_dot {Y : Family} (f : Geometry.Flag Y) (i j : Fin 3) :
    dot (xyz3 f i) (xyz3 f j)=(gval (flagType f) i j:ℝ) := by
  have law (a b : Triple) : dot ((3:ℝ) • a) ((3:ℝ) • b)=9*dot a b := by simp [dot]; ring
  rw [xyz3,xyz3,law,round_inner,edge_gram,←(native _ i j).1]
  push_cast; ring

theorem xyz_norm {Y : Family} (f : Geometry.Flag Y) (i : Fin 3) : dot (xyz3 f i) (xyz3 f i)=9 := by
  rw [xyz_dot,(native _ i i).2 rfl]; norm_num

def cross (a b : Triple) : Triple := (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
def triple (a b c : Triple) : ℝ := dot (cross a b) c

private theorem expand (a b c : Triple) :
    (dot a a*dot b b-(dot a b)^2) • c =
      (dot b b*dot a c-dot a b*dot b c) • a +
      (dot a a*dot b c-dot a b*dot a c) • b + triple a b c • cross a b := by
  ext <;> simp [dot,triple,cross] <;> ring

private theorem det_sq (a b c : Triple) : (triple a b c)^2 =
    dot a a*dot b b*dot c c+2*dot a b*dot a c*dot b c-
    dot a a*(dot b c)^2-dot b b*(dot a c)^2-dot c c*(dot a b)^2 := by
  simp [dot,cross,triple]; ring

def wedgeRe (w : Fin 5) : Int := ![8,2,1,4,3] w
def wedgeIm (w : Fin 5) : Int := ![15,9,3,3,4] w
private def test (K : Kind) (t : Fin 7) : Prop :=
  let g := gval t 0 1
  let h := gval t 0 2
  let k := gval t 1 2
  (detSize K)^2=729+2*g*h*k-9*k^2-9*h^2-9*g^2 ∧
    0<81-g^2 ∧ 0<9+g-h-k ∧
    ∃ w : Fin 5, ∃ m : Fin 13, m.val>0 ∧
      9*k-g*h=(m.val:Int)*wedgeRe w ∧ 3*detSize K=(m.val:Int)*wedgeIm w

private instance (K : Kind) (t : Fin 7) : Decidable (test K t) := by unfold test; infer_instance

private theorem table (K : Kind) : ∀ t : Fin 7, threeTypes K t=true → test K t := by
  cases K <;> decide +kernel

theorem third_det {Y : Family} (f : Geometry.Flag Y) :
    |triple (xyz3 f 0) (xyz3 f 1) (xyz3 f 2)|=(detSize f.kind:ℝ) := by
  let P := xyz3 f
  have h := det_sq (P 0) (P 1) (P 2)
  simp only [P,xyz_norm,xyz_dot] at h
  have scalar := (table f.kind _ (triangle_metric f)).1
  have d : (triple (P 0) (P 1) (P 2))^2=(detSize f.kind:ℝ)^2 := by
    rw [h]
    exact_mod_cast (by linarith only [scalar] :
      9*9*9+2*gval (flagType f) 0 1*gval (flagType f) 0 2*gval (flagType f) 1 2-
       9*(gval (flagType f) 1 2)^2-9*(gval (flagType f) 0 2)^2-9*(gval (flagType f) 0 1)^2=(detSize f.kind)^2)
  have pos (K : Kind) : 0≤(detSize K:ℝ) := by cases K <;> norm_num [detSize]
  exact (sq_eq_sq₀ (abs_nonneg _) (pos _)).mp ((sq_abs _).trans d)

/-- Each of the two signed candidate points is a rational expression in the
first two vertices. The certificate uses the actual absolute oriented volume. -/
theorem third_vertex {Y : Family} (f : Geometry.Flag Y) :
    let a := xyz3 f 0; let b := xyz3 f 1; let c := xyz3 f 2
    let g : ℝ := gval (flagType f) 0 1; let h : ℝ := gval (flagType f) 0 2; let k : ℝ := gval (flagType f) 1 2
    ∃ s : Int, (s=detSize f.kind ∨ s= -detSize f.kind) ∧
      c=(81-g^2)⁻¹ • ((9*h-g*k) • a+(9*k-g*h) • b+(s:ℝ) • cross a b) := by
  dsimp only
  let P := xyz3 f
  have vol := third_det f
  have db := expand (P 0) (P 1) (P 2)
  simp only [P,xyz_norm,xyz_dot] at db
  have pos : (0:ℝ)<81-(gval (flagType f) 0 1:ℝ)^2 := by exact_mod_cast (table f.kind _ (triangle_metric f)).2.1
  norm_num1 at db
  have sign : ∃ s : Int, (s=detSize f.kind ∨ s= -detSize f.kind) ∧ triple (P 0) (P 1) (P 2)=(s:ℝ) := by
    by_cases h : 0≤triple (P 0) (P 1) (P 2)
    · exact ⟨_,Or.inl rfl,(abs_of_nonneg h).symm.trans vol⟩
    · exact ⟨-detSize f.kind,Or.inr rfl,by push_cast; rw [abs_of_neg (lt_of_not_ge h)] at vol; linarith only [vol]⟩
  obtain ⟨s,kind,hs⟩ := sign
  exact ⟨s,kind,by rw [←hs,←db,inv_smul_smul₀ pos.ne']⟩

def projectTangent (a b : Triple) : Triple := (9:ℝ) • b-dot a b • a

/-- Positive scalar multiples of (Re, Im) give respectively the tangent-plane
dot product and the magnitude of its oriented area in the ordinary round metric. -/
theorem wedge_rotation {Y : Family} (f : Geometry.Flag Y) :
    let a := xyz3 f 0; let v := projectTangent a (xyz3 f 1); let w := projectTangent a (xyz3 f 2)
    ∃ j : Fin 5, ∃ m : ℝ, 0<m ∧ dot v w=m*wedgeRe j ∧ |triple a v w|/3=m*wedgeIm j := by
  dsimp only
  let P := xyz3 f
  have pro (a b c : Triple) (norm : dot a a=9) :
      dot (projectTangent a b) (projectTangent a c)=9*(9*dot b c-dot a b*dot a c) := by
    have eq : dot (projectTangent a b) (projectTangent a c)=81*dot b c+(dot a a-18)*dot a b*dot a c := by
      simp [dot,projectTangent]; ring
    rw [eq,norm]; ring
  have tr (a b c : Triple) : triple a (projectTangent a b) (projectTangent a c)=81*triple a b c := by
    simp [triple,cross,dot,projectTangent]; ring
  rw [pro _ _ _ (xyz_norm f 0),tr,abs_mul,third_det,xyz_dot,xyz_dot,xyz_dot]
  obtain ⟨j,m,mp,re,im⟩ := (table f.kind _ (triangle_metric f)).2.2.2
  refine ⟨j,(9:ℝ)*m.val,by positivity,?_,?_⟩
  · have h : (9:ℝ)*gval (flagType f) 1 2-gval (flagType f) 0 1*gval (flagType f) 0 2 =
        (m.val:ℝ)*(wedgeRe j:ℝ) := by exact_mod_cast re
    rw [h]; ring
  · have h : (3:ℝ)*detSize f.kind=(m.val:ℝ)*(wedgeIm j:ℝ) := by exact_mod_cast im
    norm_num1
    linarith

#print axioms third_vertex
#print axioms wedge_rotation
end Census.Geometry.Recovery.SiteSphere
