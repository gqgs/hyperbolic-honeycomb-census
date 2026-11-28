import GeometricGlobalGraph
import GeometricMotionOrientation

/-! The unit sphere of tangent directions in affine Klein coordinates at an
arbitrary material site. Its inner product is a positive rescaling of the
Klein metric tensor at that site; no choice of a world frame is needed. -/
namespace Census.Geometry.Recovery.SiteSphere
open Machine Set Orientation
def dot (d e : Triple) : ℝ := d.1*e.1+d.2.1*e.2.1+d.2.2*e.2.2

noncomputable def form (o : Point) (d e : Triple) : ℝ :=
  7*dot d e + (49/(1-7*o.val.dot o.val))*dot (flat o) d*dot (flat o) e
def Sphere (o : Point) := {v : Triple // form o v v=1}
instance (o : Point) : TopologicalSpace (Sphere o) := inferInstanceAs (TopologicalSpace (Subtype _))

theorem scale (o : Point) (s t : ℝ) (d e : Triple) :
    form o (s • d) (t • e) = s*t*form o d e := by simp [form,dot]; ring

theorem positive (o : Point) {d : Triple} (nd : d≠0) : 0<form o d d := by
  have non : 0<dot d d := by
    contrapose! nd
    simp [dot] at nd
    have a : d.1=0 := by nlinarith only [nd,sq_nonneg d.1,sq_nonneg d.2.1,sq_nonneg d.2.2]
    have b : d.2.1=0 := by nlinarith only [nd,sq_nonneg d.1,sq_nonneg d.2.1,sq_nonneg d.2.2]
    have c : d.2.2=0 := by nlinarith only [nd,sq_nonneg d.1,sq_nonneg d.2.1,sq_nonneg d.2.2]
    exact Prod.ext a (Prod.ext b c)
  have k : 0<49/(1-7*o.val.dot o.val) := div_pos (by norm_num) (sub_pos.mpr o.property)
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) non)
    (by rw [mul_assoc]; exact mul_nonneg k.le (mul_self_nonneg _))

theorem normalized (o : Point) {v : Triple} (h : v≠0) :
    form o ((Real.sqrt (form o v v))⁻¹ • v) ((Real.sqrt (form o v v))⁻¹ • v)=1 := by
  rw [scale,←mul_inv,←sq,Real.sq_sqrt (positive o h).le,inv_mul_cancel₀ (positive o h).ne']

private theorem polar (o y z : Point) :
    form o (flat y-flat o) (flat z-flat o) =
      (pairing o y*pairing o z-pairing y z)*(radius y*radius z) := by
  have frac (a b c r s t : ℝ) (hr : r≠0) (hs : s≠0) (ht : t≠0) :
      (a/(r*s)*(b/(r*t))-c/(s*t))*(s*t)=(a*b-r^2*c)/r^2 := by
    field_simp
  have den := (sub_pos.mpr o.property).ne'
  unfold pairing
  rw [frac _ _ _ _ _ _ (radius_pos _).ne' (radius_pos _).ne' (radius_pos _).ne',radius_sq]
  let d := 1-7*o.val.dot o.val
  have mul (a b c : ℝ) : (7*a+49/d*b*c)*d=7*a*d+49*b*c := by
    field_simp [show d≠0 from den]
  apply (eq_div_iff den).mpr
  change (7*_+49/d*_*_)*d=_
  rw [mul]
  simp only [dot,flat,xyz,d,V.dot,Prod.fst_sub,Prod.snd_sub]
  ring

noncomputable def edgeDir (o y : Point) : Triple :=
  (radius y*Real.sqrt 63)⁻¹ • (flat y-flat o)

theorem edge_pair (o y z : Point) : form o (edgeDir o y) (edgeDir o z) =
    (pairing o y*pairing o z-pairing y z)/63 := by
  rw [edgeDir,edgeDir,scale,polar]
  have s : (Real.sqrt 63)^2=63 := Real.sq_sqrt (by norm_num)
  field_simp [(radius_pos y).ne',(radius_pos z).ne',show Real.sqrt 63≠0 by positivity]
  ring_nf; rw [s]

private theorem positivePair (y z : Point) : 0<pairing y z :=
  div_pos (ChamberNearest.Klein.mixedPositive y z) (mul_pos (radius_pos y) (radius_pos z))

private theorem edge_eight {Y : Family} (f : Geometry.Flag Y) (i : Fin 3) : pairing f.x (f.neighbor i)=8 := by
  have h := (pairing_sq f.x (f.neighbor i)).trans (f.edges i)
  nlinarith [positivePair f.x (f.neighbor i)]

theorem edge_unit {Y : Family} (f : Geometry.Flag Y) (i : Fin 3) :
    form f.x (edgeDir f.x (f.neighbor i)) (edgeDir f.x (f.neighbor i))=1 := by
  rw [edge_pair,edge_eight]
  have h := (pairing_sq (f.neighbor i) (f.neighbor i)).trans (selfCosh _)
  have one : pairing (f.neighbor i) (f.neighbor i)=1 := by nlinarith [positivePair (f.neighbor i) (f.neighbor i)]
  rw [one]; norm_num

noncomputable def edgePoint {Y : Family} (f : Geometry.Flag Y) (i : Fin 3) : Sphere f.x :=
  ⟨edgeDir f.x (f.neighbor i),edge_unit f i⟩

def gramEntry (t : Fin 7) (i j : Fin 3) : Int :=
  let a := UniversalSite.neighborColumn t i
  let b := UniversalSite.neighborColumn t j
  a 0*b 0+a 1*b 1+a 2*b 2

private theorem integerGram : ∀ t : Fin 7, ∀ i j : Fin 3, 0<576-7*gramEntry t i j ∧
    UniversalSite.neighborCode t i j=(576-7*gramEntry t i j)^2 := by decide +kernel

theorem edge_gram {Y : Family} (f : Geometry.Flag Y) (i j : Fin 3) :
    form f.x (edgePoint f i).val (edgePoint f j).val =
      (gramEntry (flagType f) i j : ℝ)/81 := by
  rw [show (edgePoint f i).val=edgeDir f.x (f.neighbor i) from rfl,
    show (edgePoint f j).val=edgeDir f.x (f.neighbor j) from rfl,edge_pair,edge_eight,edge_eight]
  have eq := type_metric f i j
  rw [←pairing_sq,(integerGram (flagType f) i j).2] at eq
  push_cast at eq
  have pos : (0:ℝ)<576-7*(gramEntry (flagType f) i j : ℝ) := by exact_mod_cast (integerGram _ i j).1
  let x := pairing (f.neighbor i) (f.neighbor j)
  have same : 9*x=576-7*(gramEntry (flagType f) i j : ℝ) :=
    (sq_eq_sq₀ (by exact mul_nonneg (by norm_num) (positivePair _ _).le) pos.le).mp (by dsimp [x]; linarith only [eq])
  dsimp [x] at same
  linarith

#print axioms normalized
#print axioms edge_gram
end Census.Geometry.Recovery.SiteSphere
