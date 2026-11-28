import Projective

/-! Six integral projective reflections for the alternating four-cap chamber.
The homogeneous coordinates are (x,y,z,1) in the 7-scaled Klein ball. -/
namespace Census.FourCap
open Geometry Projective Set
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def row (i : Fin 6) : Fin 4 → Int := ![
  four (-7) (-4) (-4) 3, four (-9) 0 0 3, four (-6) (-6) 3 3,
  four 0 3 3 0, four 3 (-3) 0 0, four 0 3 (-3) 0] i

def offset (i : Fin 6) (j : Fin 4) : Int :=
  if j = 3 then 7 * row i j else -row i j

def mirrorMat (i : Fin 6) : M4 := fun j k =>
  (if j = k then 9 else 0) + offset i j * row i k

private theorem gramCert : ∀ (i : Fin 6) (j k : Fin 4),
    gram (mirrorMat i) j k = if j = k then 81 * weight j else 0 := by decide +kernel
private theorem futureCert : ∀ i, 0 < mirrorMat i 3 3 := by decide +kernel
private theorem squareCert : ∀ (i : Fin 6) (j k : Fin 4),
    prod (mirrorMat i) (mirrorMat i) j k = if j = k then 81 else 0 := by decide +kernel

theorem mirrorSim (i : Fin 6) : Sim (mirrorMat i) 81 :=
  ⟨by decide, gramCert i, futureCert i⟩

def mirrorPlacement (i : Fin 6) : Placement := ⟨mirrorMat i, mirrorMat i, 81, 81, 81⟩
theorem mirrorPlacement_valid (i : Fin 6) : (mirrorPlacement i).Valid :=
  ⟨mirrorSim i, mirrorSim i, by decide +revert, squareCert i, squareCert i⟩
noncomputable def mirror (i : Fin 6) : Motion := Placement.motion (mirrorPlacement_valid i)
theorem mirror_apply (i : Fin 6) (x : Point) : (mirror i).toEquiv x = act (mirrorSim i) x := rfl

noncomputable def gapV (i : Fin 6) (v : V) : ℝ :=
  ∑ j, (row i j : ℝ) * hom v j
noncomputable def gap (i : Fin 6) (p : Point) : ℝ := gapV i p.val

def chamber : Set Point := {p | ∀ i, 0 ≤ gap i p}
def wall (i : Fin 6) : Set Point := {p | gap i p = 0}

theorem mirror_step (i : Fin 6) (p : Point) (j : Fin 4) :
    mv (mirrorMat i) (hom p.val) j =
    9 * hom p.val j + (offset i j : ℝ) * gap i p := by
  unfold mv mirrorMat gap gapV
  simp only [Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · classical
    simp [ite_mul,apply_ite]
  · apply Finset.sum_congr rfl
    intro k _; ring

theorem wallFix (i : Fin 6) (p : Point) (h : gap i p = 0) : (mirror i).toEquiv p = p := by
  apply Subtype.ext
  change affine (mv (mirrorMat i) (hom p.val)) = p.val
  unfold affine
  rw [mirror_step i p 0,mirror_step i p 1,mirror_step i p 2,mirror_step i p 3,h]
  change V.mk ((9*p.val.x + _*0)/(9*1+_*0)) ((9*p.val.y + _*0)/(9*1+_*0)) ((9*p.val.z + _*0)/(9*1+_*0)) = _
  simp

theorem mirror_involutive (i : Fin 6) : Function.Involutive (mirror i).toEquiv :=
  act_cancel (mirrorSim i) (mirrorSim i) (by norm_num : (81 : Int) ≠ 0) (squareCert i)

theorem continuousGap (i : Fin 6) : Continuous (gap i) := by
  have hx : Continuous (fun p : Point => p.val.x) := continuous_fst.comp flatContinuous
  have hy : Continuous (fun p : Point => p.val.y) := continuous_fst.comp (continuous_snd.comp flatContinuous)
  have hz : Continuous (fun p : Point => p.val.z) := continuous_snd.comp (continuous_snd.comp flatContinuous)
  unfold gap gapV
  simp [hom,four,Fin.sum_univ_four]
  fun_prop

def cornerWalls (c : Fin 8) : Fin 3 → Fin 6 := ![
  ![0,1,2], ![0,1,5], ![0,2,4], ![0,4,5], ![1,2,3], ![1,3,5],
  ![2,3,4], ![3,4,5]] c

/-- Homogeneous factor before chart division; positive for any two Klein points. -/
noncomputable def pairing (a b : Point) : ℝ := 1 - 7 * a.val.dot b.val
theorem pairing_pos (a b : Point) : 0 < pairing a b := by
  have ha := a.property
  have hb := b.property
  unfold pairing V.dot at *
  nlinarith only [ha,hb,sq_nonneg (a.val.x-b.val.x),sq_nonneg (a.val.y-b.val.y),
    sq_nonneg (a.val.z-b.val.z)]

/-- The time coordinate is retained so affine normalization never changes a sign. -/
theorem mirror_pairing (i : Fin 6) (a x : Point) :
    pairing a ((mirror i).toEquiv x) =
      (9 * pairing a x + 7 * gap i a * gap i x) / mv (mirrorMat i) (hom x.val) 3 := by
  let d := mv (mirrorMat i) (hom x.val) 3
  have nz : d ≠ 0 := time_ne (mirrorSim i) x
  change 1 - 7 * (a.val.x * (_ / d) + a.val.y * (_ / d) + a.val.z * (_ / d)) = _ / d
  apply (eq_div_iff nz).mpr
  have eqd : d = 9 + (offset i 3 : ℝ) * gap i x := by
    simpa only [show hom x.val 3 = 1 from rfl,mul_one] using mirror_step i x 3
  change (1 - 7 * (a.val.x * (mv (mirrorMat i) (hom x.val) 0 / d) + a.val.y * (mv (mirrorMat i) (hom x.val) 1 / d) + a.val.z * (mv (mirrorMat i) (hom x.val) 2 / d))) * d = _
  rw [mirror_step i x 0,mirror_step i x 1,mirror_step i x 2]
  field_simp [nz]
  rw [eqd]
  have hgap : 7 * gap i a = (offset i 3 : ℝ) - 7*((offset i 0:ℝ)*a.val.x +
      (offset i 1:ℝ)*a.val.y + (offset i 2:ℝ)*a.val.z) := by
    simp only [gap,gapV,Fin.sum_univ_four]
    change 7 * ((row i 0:ℝ)*a.val.x + (row i 1:ℝ)*a.val.y + (row i 2:ℝ)*a.val.z + (row i 3:ℝ)*1) = ((7*row i 3 : Int):ℝ) - 7*((-row i 0 : Int)*a.val.x + (-row i 1 : Int)*a.val.y + (-row i 2 : Int)*a.val.z)
    push_cast; ring
  simp only [show hom x.val 0 = x.val.x from rfl,show hom x.val 1 = x.val.y from rfl,show hom x.val 2 = x.val.z from rfl,pairing,V.dot]
  linear_combination -(gap i x) * hgap

noncomputable def anchor : Point :=
  ⟨⟨1/10,1/20,0⟩,by norm_num [V.dot]⟩
theorem anchor_strict (i : Fin 6) : 0 < gap i anchor := by
  fin_cases i <;> simp only [gap,gapV,Fin.sum_univ_four] <;> norm_num (config := {decide := true}) [anchor,row,hom,four]

noncomputable def energy (p z : Point) := pairing anchor z / pairing p z

theorem energy_decreases {p z : Point} {i : Fin 6} (hi : gap i p = 0) (hz : gap i z < 0) :
    energy p ((mirror i).toEquiv z) < energy p z := by
  unfold energy
  rw [mirror_pairing, mirror_pairing, hi]
  have pos := pairing_pos p z
  have den := time_ne (mirrorSim i) z
  have bad := mul_neg_of_pos_of_neg (anchor_strict i) hz
  simp only [mul_zero,zero_mul,add_zero, div_div_div_cancel_right₀ den]
  apply (div_lt_div_iff₀ (by positivity : 0 < 9 * pairing p z) pos).mpr
  nlinarith only [mul_neg_of_neg_of_pos bad pos]

theorem gapV_coordinates (i : Fin 6) (v : V) :
    gapV i v = (row i 0:ℝ)*v.x + (row i 1:ℝ)*v.y + (row i 2:ℝ)*v.z + row i 3 := by
  simp only [gapV,Fin.sum_univ_four]
  change _ + (row i 3 : ℝ) * 1 = _
  rw [mul_one]; rfl
@[simp] theorem gapV_0 (v : V) : gapV 0 v = 3-7*v.x-4*v.y-4*v.z := by
  rw [gapV_coordinates]
  change ((-7:Int):ℝ)*v.x + ((-4:Int):ℝ)*v.y + ((-4:Int):ℝ)*v.z + ((3:Int):ℝ) = _
  push_cast; ring
@[simp] theorem gapV_1 (v : V) : gapV 1 v = 3-9*v.x := by
  rw [gapV_coordinates]
  change ((-9:Int):ℝ)*v.x + ((0:Int):ℝ)*v.y + ((0:Int):ℝ)*v.z + ((3:Int):ℝ) = _
  push_cast; ring
@[simp] theorem gapV_2 (v : V) : gapV 2 v = 3-6*v.x-6*v.y+3*v.z := by
  rw [gapV_coordinates]
  change ((-6:Int):ℝ)*v.x + ((-6:Int):ℝ)*v.y + ((3:Int):ℝ)*v.z + ((3:Int):ℝ) = _
  push_cast; ring
@[simp] theorem gapV_3 (v : V) : gapV 3 v = 3*v.y+3*v.z := by
  rw [gapV_coordinates]
  change ((0:Int):ℝ)*v.x + ((3:Int):ℝ)*v.y + ((3:Int):ℝ)*v.z + ((0:Int):ℝ) = _
  push_cast; ring
@[simp] theorem gapV_4 (v : V) : gapV 4 v = 3*v.x-3*v.y := by
  rw [gapV_coordinates]
  change ((3:Int):ℝ)*v.x + ((-3:Int):ℝ)*v.y + ((0:Int):ℝ)*v.z + ((0:Int):ℝ) = _
  push_cast; ring
@[simp] theorem gapV_5 (v : V) : gapV 5 v = 3*v.y-3*v.z := by
  rw [gapV_coordinates]
  change ((0:Int):ℝ)*v.x + ((3:Int):ℝ)*v.y + ((-3:Int):ℝ)*v.z + ((0:Int):ℝ) = _
  push_cast; ring
/-- Opposite pairs cannot be simultaneously active; every stratum lies on
walls drawn from one of the eight corner triples. -/
theorem active_subset_corner {p : Point} (hp : p ∈ chamber) :
    ∃ c, ∀ i, gap i p = 0 → i ∈ range (cornerWalls c) := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have d0 : ¬ (gap 0 p = 0 ∧ gap 3 p = 0) := by
    rintro ⟨a,b⟩; simp [gap] at a b h0 h1 h2 h3 h4 h5; linarith
  have d1 : ¬ (gap 1 p = 0 ∧ gap 4 p = 0) := by
    rintro ⟨a,b⟩; simp [gap] at a b h0 h1 h2 h3 h4 h5; linarith
  have d2 : ¬ (gap 2 p = 0 ∧ gap 5 p = 0) := by
    rintro ⟨a,b⟩; simp [gap] at a b h0 h1 h2 h3 h4 h5; linarith
  classical
  let mask (i : Fin 6) : Bool := decide (gap i p = 0)
  have finiteCheck : ∀ v : Fin 6 → Bool,
      ¬ (v 0 = true ∧ v 3 = true) → ¬ (v 1 = true ∧ v 4 = true) →
      ¬ (v 2 = true ∧ v 5 = true) →
      ∃ c : Fin 8, ∀ i, v i = true → ∃ j : Fin 3, cornerWalls c j = i := by decide +kernel
  obtain ⟨c,h⟩ := finiteCheck mask (by simpa [mask] using d0)
    (by simpa [mask] using d1) (by simpa [mask] using d2)
  exact ⟨c,fun i hi => h i (by simp [mask,hi])⟩

def polytope : Set Triple := {q | ∀ i, 0 ≤ gapV i (vec q)}

/-- An exact degree-two certificate in the six nonnegative affine gaps. -/
theorem sharp_bound (v : V) (hv : ∀ i, 0 ≤ gapV i v) : v.dot v ≤ 5 / 36 := by
  have identity : 1296 * (5/36 - v.dot v) =
    3*gapV 0 v*gapV 2 v + 63*gapV 0 v*gapV 3 v + 3*gapV 0 v*gapV 4 v +
    6*gapV 0 v*gapV 5 v + 17*gapV 1 v*gapV 2 v + 63*gapV 1 v*gapV 4 v +
    9*gapV 1 v*gapV 5 v + 32*gapV 2 v*gapV 4 v + 64*gapV 2 v*gapV 5 v := by
    simp [V.dot]; ring
  have p0 := hv 0
  have p1 := hv 1
  have p2 := hv 2
  have p3 := hv 3
  have p4 := hv 4
  have p5 := hv 5
  have nn : 0 ≤ 1296 * (5/36 - v.dot v) := by rw [identity]; positivity
  linarith

theorem compact_polytope : IsCompact polytope := by
  have closed : IsClosed polytope := by
    have eq : polytope = ⋂ i : Fin 6, {q | 0 ≤ gapV i (vec q)} := by ext; simp [polytope]
    rw [eq]
    apply isClosed_iInter; intro i
    apply isClosed_le continuous_const
    simp only [gapV_coordinates,vec]
    fun_prop
  apply (isCompact_Icc (α:=Triple) (a:=(-1,-1,-1)) (b:=(1,1,1))).of_isClosed_subset closed
  intro q h
  have a := h 1
  have b := h 3
  have c := h 4
  have d := h 5
  simp [vec] at a b c d
  change (-1 ≤ q.1 ∧ -1 ≤ q.2.1 ∧ -1 ≤ q.2.2) ∧ q.1 ≤ 1 ∧ q.2.1 ≤ 1 ∧ q.2.2 ≤ 1
  exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩

theorem convex_polytope : Convex ℝ polytope := by
  intro x hx y hy a b ha hb hab i
  have bound := add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  change 0 ≤ gapV i ⟨a*x.1+b*y.1,a*x.2.1+b*y.2.1,a*x.2.2+b*y.2.2⟩
  simp only [gapV_coordinates,vec] at bound ⊢
  nlinarith only [bound,congrArg (fun t : ℝ => t*(row i 3:ℝ)) hab]

def embedPolytope (q : polytope) : Point := ⟨vec q.val,by
  have hr := sharp_bound (vec q.val) q.property
  linarith⟩
theorem embed_polytope_continuous : Continuous embedPolytope := by
  apply Metric.continuous_iff.mpr
  intro x ε hε; exact ⟨ε,hε,fun _ h => h⟩
theorem chamber_eq_range : chamber = range embedPolytope := by
  ext p; constructor
  · intro h; exact ⟨⟨flat p,h⟩,rfl⟩
  · rintro ⟨z,rfl⟩; exact z.property

theorem compact_chamber : IsCompact chamber := by
  rw [chamber_eq_range]
  letI : CompactSpace polytope := isCompact_iff_compactSpace.mp compact_polytope
  exact isCompact_range embed_polytope_continuous

theorem preconnected_chamber : IsPreconnected chamber := by
  rw [chamber_eq_range]
  letI : PreconnectedSpace polytope := isPreconnected_iff_preconnectedSpace.mp convex_polytope.isPreconnected
  exact isPreconnected_range embed_polytope_continuous

/-- Primitive finite homogeneous coordinates in the same order as the eight wall triples. -/
def cornerNum (c : Fin 8) : Fin 4 → Int := ![
  four 2 1 0 6, four 4 1 1 12, four 7 7 1 27, four 1 1 1 5,
  four 3 1 (-1) 9, four 1 0 0 3, four 1 1 (-1) 5, four 0 0 0 1] c

noncomputable def cornerVec (c : Fin 8) : V :=
  ⟨(cornerNum c 0:ℝ) / cornerNum c 3, (cornerNum c 1:ℝ) / cornerNum c 3,
    (cornerNum c 2:ℝ) / cornerNum c 3⟩

def cornerGap (i : Fin 6) (c : Fin 8) : Int := ∑ j, row i j * cornerNum c j
private theorem cornerDens : ∀ c, 0 < cornerNum c 3 := by decide +kernel
private theorem cornerSign : ∀ i c, 0 ≤ cornerGap i c ∧
    (cornerGap i c = 0 ↔ ∃ j, cornerWalls c j = i) := by decide +kernel

theorem cornerVecGap (c : Fin 8) (i : Fin 6) :
    gapV i (cornerVec c) = (cornerGap i c:ℝ) / cornerNum c 3 := by
  rw [gapV_coordinates]
  simp only [cornerVec,cornerGap,Fin.sum_univ_four,Int.cast_add,Int.cast_mul]
  field_simp [show (cornerNum c 3 : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt (cornerDens c))]
  
private theorem cornerNN (c : Fin 8) (i : Fin 6) : 0 ≤ gapV i (cornerVec c) := by
  rw [cornerVecGap]
  exact div_nonneg (by exact_mod_cast (cornerSign i c).1) (by exact_mod_cast (cornerDens c).le)

noncomputable def cornerPoint (c : Fin 8) : Point := ⟨cornerVec c,by
  have hb := sharp_bound _ (cornerNN c); linarith⟩
theorem corner_mem (c : Fin 8) : cornerPoint c ∈ chamber := cornerNN c
theorem corner_incidence (i : Fin 6) (c : Fin 8) :
    gap i (cornerPoint c) = 0 ↔ i ∈ range (cornerWalls c) := by
  change gapV i (cornerVec c) = 0 ↔ _
  rw [cornerVecGap, div_eq_zero_iff]
  have nz : (cornerNum c 3 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (cornerDens c))
  simpa [nz] using (cornerSign i c).2

theorem wall_nonempty (i : Fin 6) : ∃ p ∈ chamber, gap i p = 0 := by
  have allWalls : ∀ i : Fin 6, ∃ c : Fin 8, ∃ j : Fin 3, cornerWalls c j = i := by decide +kernel
  obtain ⟨c,j,h⟩ := allWalls i
  exact ⟨cornerPoint c,corner_mem c,(corner_incidence i c).mpr ⟨j,h⟩⟩

/-- Any point on all three of these planes equals their indicated corner. -/
theorem corner_unique (c : Fin 8) (p : Point) (hp : ∀ j, gap (cornerWalls c j) p = 0) :
    p = cornerPoint c := by
  have a := hp 0
  have b := hp 1
  have d := hp 2
  have extV {u v : V} (x : u.x = v.x) (y : u.y = v.y) (z : u.z = v.z) : u = v := by
    cases u; cases v; simp_all
  apply Subtype.ext
  fin_cases c
  · change gap 0 p = 0 at a
    change gap 1 p = 0 at b
    change gap 2 p = 0 at d
    simp [gap] at a b d
    change p.val = V.mk (((2:Int):ℝ)/((6:Int):ℝ)) (((1:Int):ℝ)/((6:Int):ℝ)) (((0:Int):ℝ)/((6:Int):ℝ))
    apply extV <;> dsimp <;> push_cast <;> linarith
  · change gap 0 p = 0 at a
    change gap 1 p = 0 at b
    change gap 5 p = 0 at d
    simp [gap] at a b d
    change p.val = V.mk (((4:Int):ℝ)/((12:Int):ℝ)) (((1:Int):ℝ)/((12:Int):ℝ)) (((1:Int):ℝ)/((12:Int):ℝ))
    apply extV <;> dsimp <;> push_cast <;> linarith
  · change gap 0 p = 0 at a
    change gap 2 p = 0 at b
    change gap 4 p = 0 at d
    simp [gap] at a b d
    change p.val = V.mk (((7:Int):ℝ)/((27:Int):ℝ)) (((7:Int):ℝ)/((27:Int):ℝ)) (((1:Int):ℝ)/((27:Int):ℝ))
    apply extV <;> dsimp <;> push_cast <;> linarith
  · change gap 0 p = 0 at a
    change gap 4 p = 0 at b
    change gap 5 p = 0 at d
    simp [gap] at a b d
    change p.val = V.mk (((1:Int):ℝ)/((5:Int):ℝ)) (((1:Int):ℝ)/((5:Int):ℝ)) (((1:Int):ℝ)/((5:Int):ℝ))
    apply extV <;> dsimp <;> push_cast <;> linarith
  · change gap 1 p = 0 at a
    change gap 2 p = 0 at b
    change gap 3 p = 0 at d
    simp [gap] at a b d
    change p.val = V.mk (((3:Int):ℝ)/((9:Int):ℝ)) (((1:Int):ℝ)/((9:Int):ℝ)) (((-1:Int):ℝ)/((9:Int):ℝ))
    apply extV <;> dsimp <;> push_cast <;> linarith
  · change gap 1 p = 0 at a
    change gap 3 p = 0 at b
    change gap 5 p = 0 at d
    simp [gap] at a b d
    change p.val = V.mk (((1:Int):ℝ)/((3:Int):ℝ)) (((0:Int):ℝ)/((3:Int):ℝ)) (((0:Int):ℝ)/((3:Int):ℝ))
    apply extV <;> dsimp <;> push_cast <;> linarith
  · change gap 2 p = 0 at a
    change gap 3 p = 0 at b
    change gap 4 p = 0 at d
    simp [gap] at a b d
    change p.val = V.mk (((1:Int):ℝ)/((5:Int):ℝ)) (((1:Int):ℝ)/((5:Int):ℝ)) (((-1:Int):ℝ)/((5:Int):ℝ))
    apply extV <;> dsimp <;> push_cast <;> linarith
  · change gap 3 p = 0 at a
    change gap 4 p = 0 at b
    change gap 5 p = 0 at d
    simp [gap] at a b d
    change p.val = V.mk (((0:Int):ℝ)/((1:Int):ℝ)) (((0:Int):ℝ)/((1:Int):ℝ)) (((0:Int):ℝ)/((1:Int):ℝ))
    apply extV <;> dsimp <;> push_cast <;> linarith

#print axioms corner_unique
#print axioms wall_nonempty
#print axioms active_subset_corner
#print axioms compact_chamber
#print axioms preconnected_chamber
#print axioms mirrorPlacement_valid
#print axioms wallFix
#print axioms energy_decreases
end Census.FourCap
