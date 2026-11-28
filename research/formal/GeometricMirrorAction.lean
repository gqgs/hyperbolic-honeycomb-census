import GeometricMotionOrientation
import GeometricMotionFaces
import Cocompact

/-! Transport through ambient isometries preserves all geometric
eligibility conditions. Reflection in the first coordinate plane reverses
every homogeneous affine volume in the Klein chart. -/
namespace Census.Geometry.Orientation
open Set Matrix

def imageFamily (g : Motion) (X : Family) : Family := (fun c : Cell => g.toEquiv '' c) '' X

theorem image_maps (g : Motion) (X : Family) : maps g X (imageFamily g X) := by
  intro c
  refine ⟨fun hc => ⟨c,hc,rfl⟩,?_⟩
  rintro ⟨d,hd,h⟩
  exact (Set.image_injective.mpr g.toEquiv.injective h) ▸ hd

private theorem map_site {X Y : Family} {g : Motion} (h : maps g X Y) {x : Point} (hx : site X x) :
    site Y (g.toEquiv x) := by
  obtain ⟨c,hc,k,cor⟩ := hx
  exact ⟨_,(h _).mp hc,k,corner_transport cor⟩

private def incidences {X Y : Family} {g : Motion} (h : maps g X Y) (x : Point) (k : Kind) :
    {c : Cell // c ∈ X ∧ corner k c x} ≃ {c : Cell // c ∈ Y ∧ corner k c (g.toEquiv x)} where
  toFun c := ⟨g.toEquiv '' c.val,(h _).mp c.property.1,corner_transport c.property.2⟩
  invFun c := ⟨g.inv.toEquiv '' c.val,(maps_inv h _).mp c.property.1,by
    simpa only [Motion.inv,Equiv.symm_apply_apply] using corner_transport (g:=g.inv) c.property.2⟩
  left_inv c := Subtype.ext (by simp [Motion.inv])
  right_inv c := Subtype.ext (by simp [Motion.inv])

/-- A metric ball about an arbitrary center lies in an explicit origin-centered
sublevel. The inequality also applies at the center and to zero radius. -/
theorem origin_distance_control (o y : Point) :
    coshSq origin y ≤ (4/(1-7*o.val.dot o.val))*coshSq o y := by
  let a := 1-7*o.val.dot o.val
  let b := 1-7*y.val.dot y.val
  let m := 1-7*o.val.dot y.val
  have ha : 0<a := sub_pos.mpr o.property
  have hb : 0<b := sub_pos.mpr y.property
  have hm : 0<m := ChamberNearest.Klein.mixedPositive o y
  have bd : a ≤ 2*m := ChamberNearest.Klein.mixedLower o y
  have sq : a^2 ≤ 4*m^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr bd) (show 0≤2*m+a by linarith)]
  change (1-7*origin.val.dot y.val)^2 / ((1-7*origin.val.dot origin.val)*b) ≤ (4/a)*(m^2/(a*b))
  simp only [origin,V.dot,zero_mul,zero_add,mul_zero,sub_zero,one_pow,one_mul]
  field_simp [ha.ne',hb.ne']
  nlinarith only [sq]

theorem eligible_image_any (X : Tiling) (g : Motion) : Eligible (imageFamily g X.val) := by
  let m := image_maps g X.val
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨c,hc,rfl⟩
    obtain ⟨k,s,cs⟩ := X.property.models c hc
    refine ⟨k,s.then g,?_⟩
    change g.toEquiv '' c=_
    rw [cs,Set.image_image]
    rfl
  · intro y
    obtain ⟨x,rfl⟩ := g.toEquiv.surjective y
    obtain ⟨c,hc,mem⟩ := X.property.covers x
    exact ⟨_,(m _).mp hc,⟨x,mem,rfl⟩⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne
    have h := X.property.faceToFace a ha b hb (fun eq => ne (congrArg _ eq))
    rw [←Set.image_inter g.toEquiv.injective]
    rcases h with disj|⟨fa,fb⟩
    · exact Or.inl (by rw [disj,Set.image_empty])
    · exact Or.inr ⟨MetricHalfspace.face_image g fa,MetricHalfspace.face_image g fb⟩
  · intro R
    let o := g.toEquiv.symm origin
    let scale := 4/(1-7*o.val.dot o.val)
    have nonnegative : 0≤scale := le_of_lt (div_pos (by norm_num) (sub_pos.mpr o.property))
    apply ((X.property.locallyFinite (scale*R)).image (fun c : Cell => g.toEquiv '' c)).subset
    rintro _ ⟨⟨c,hc,rfl⟩,z,⟨w,hw,rfl⟩,bd⟩
    have metric := g.metric o w
    rw [show g.toEquiv o=origin from g.toEquiv.apply_symm_apply _] at metric
    exact ⟨c,⟨hc,w,hw,(origin_distance_control o w).trans
      (mul_le_mul_of_nonneg_left (metric ▸ bd) nonnegative)⟩,rfl⟩
  · intro y hy k
    obtain ⟨x,rfl⟩ := g.toEquiv.surjective y
    have site' := map_site (maps_inv m) hy
    change site X.val (g.toEquiv.symm (g.toEquiv x)) at site'
    rw [Equiv.symm_apply_apply] at site'
    exact ⟨(incidences m x k).symm.trans (X.property.incidence x site' k).some⟩
  · intro x hx y hy
    obtain ⟨a,ha,hit⟩ := X.property.vertexTransitive _ (map_site (maps_inv m) hx) _ (map_site (maps_inv m) hy)
    refine ⟨(g.inv.then a).then g,maps_then (maps_then (maps_inv m) ha) m,?_⟩
    change g.toEquiv (a.toEquiv (g.inv.toEquiv x))=y
    rw [hit]
    exact g.toEquiv.apply_symm_apply _

theorem eligible_image (X : Tiling) (g : Motion) (fixed : g.toEquiv origin=origin) :
    Eligible (imageFamily g X.val) := by
  clear fixed
  exact eligible_image_any X g

#print axioms origin_distance_control
#print axioms eligible_image_any

theorem eligible_iff_maps {X Y : Family} {g : Motion} (h : maps g X Y) (fixed : g.toEquiv origin=origin) :
    Eligible X ↔ Eligible Y := by
  have descend {U W : Family} {t : Motion} (m : maps t U W) (fix : t.toEquiv origin=origin) (u : Eligible U) :
      Eligible W := by
    have eq : imageFamily t U=W := by
      ext c
      constructor
      · rintro ⟨s,hs,rfl⟩; exact (m _).mp hs
      · intro hc
        refine ⟨t.toEquiv.symm '' c,(maps_inv m _).mp hc,?_⟩
        simp
    exact eq ▸ eligible_image ⟨U,u⟩ t fix
  exact ⟨descend h fixed,descend (maps_inv h) (g.toEquiv.symm_apply_eq.mpr fixed.symm)⟩

private def reflectV (x : V) : V := ⟨-x.x,x.y,x.z⟩
private theorem reflect_dot (x y : V) : (reflectV x).dot (reflectV y)=x.dot y := by
  simp [reflectV,V.dot]
private def reflectPoint (x : Point) : Point :=
  ⟨reflectV x.val,by rw [reflect_dot]; exact x.property⟩
private theorem twice (x : Point) : reflectPoint (reflectPoint x)=x := by
  apply Subtype.ext
  cases x with | mk x hx =>
    cases x
    simp [reflectPoint,reflectV]

def mirror : Motion where
  toEquiv := ⟨reflectPoint,reflectPoint,twice,twice⟩
  metric x y := by
    change coshSq (reflectPoint x) (reflectPoint y)=coshSq x y
    simp [coshSq,reflectPoint,reflect_dot]

theorem mirror_fixed : mirror.toEquiv origin=origin := by
  apply Subtype.ext
  change reflectV origin.val=origin.val
  simp [reflectV,origin]

def mirrorTiling (X : Tiling) : Tiling := ⟨imageFamily mirror X.val,eligible_image X mirror mirror_fixed⟩
theorem mirror_maps (X : Tiling) : maps mirror X.val (mirrorTiling X).val := image_maps _ _

theorem mirror_volume (p : Quad) : volume (mirror.toEquiv ∘ p) = -volume p := by
  let s : Fin 4 → ℝ := ![-1,1,1,1]
  have eq : homogeneous (mirror.toEquiv ∘ p)=Matrix.of (fun i j => s j * homogeneous p i j) := by
    ext i j
    fin_cases j <;> simp [s,homogeneous,coord,mirror,reflectPoint,reflectV]
  rw [volume,eq,Matrix.det_mul_row,Fin.prod_univ_four]
  change (-1:ℝ)*1*1*1*(homogeneous p).det = -(homogeneous p).det
  ring

#print axioms eligible_iff_maps
#print axioms mirror_maps
#print axioms mirror_volume
end Census.Geometry.Orientation
