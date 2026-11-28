import FaceReality
namespace Census.Geometry
open Set
def radiusNumerator : Kind → Int | .tetra => 3 | .truncatedTetra => 11 | .truncatedOcta => 5
def minimumProduct : Kind → Int | .tetra => -1 | .truncatedTetra => -9 | .truncatedOcta => -5
def diameterSquared : Kind → ℝ | .tetra => 64 | .truncatedTetra => 1296 | .truncatedOcta => 5041
noncomputable def rad (k : Kind) := (radiusNumerator k:ℝ)/(denom k)^2
noncomputable def leastProduct (k : Kind) := (minimumProduct k:ℝ)/(denom k)^2

theorem protoStats (k : Kind) : (sites k).all (fun a => decide (ip a a = radiusNumerator k) &&
    (sites k).all (fun b => decide (minimumProduct k ≤ ip a b)) &&
    (sites k).any (fun b => decide (minimumProduct k = ip a b))) = true := by cases k <;> decide +kernel

theorem seedBounds (k : Kind) {x : Point} (hx : seed k x) :
    x.val.dot x.val = rad k ∧ (∀ y, seed k y → leastProduct k ≤ x.val.dot y.val) ∧
    ∃ y, seed k y ∧ x.val.dot y.val = leastProduct k := by
  obtain ⟨a,ha,eq⟩ := hx
  obtain ⟨⟨own,bounds⟩,hit⟩ := (by simpa only [Bool.and_eq_true] using List.all_eq_true.mp (protoStats k) a ha :
    (_ ∧ _) ∧ _)
  refine ⟨?_,?_,?_⟩
  · rw [eq,dotCoord,of_decide_eq_true own]; rfl
  · rintro y ⟨b,hb,ey⟩
    rw [eq,ey,dotCoord]
    exact div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true (List.all_eq_true.mp bounds b hb))
      (sq_nonneg _)
  · obtain ⟨b,hb,pr⟩ := List.any_eq_true.mp hit
    exact ⟨placedSite _ b hb,⟨_,hb,rfl⟩,by
      change x.val.dot (coord k b) = _; rw [eq,dotCoord,← of_decide_eq_true pr]; rfl⟩

theorem finiteModelSites (k : Kind) : {p : Point | seed k p}.Finite := by
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply ((sites k).finite_toSet.image (coord k)).subset
  rintro _ ⟨p,⟨a,ha,eq⟩,rfl⟩; exact ⟨a,ha,eq.symm⟩

theorem existsSeed (k : Kind) : ∃ x : Point, seed k x := by
  have h : 0 < (sites k).length := by cases k <;> decide
  exact ⟨placedSite _ _ (List.getElem_mem (l:=sites k) h),_,List.getElem_mem h,rfl⟩

theorem modelRadius (k : Kind) {x : Point} (hx : x ∈ solid k) :
    x.val.dot x.val ≤ rad k ∧ (x.val.dot x.val = rad k → seed k x) := by
  obtain ⟨s,hs,high⟩ := Set.exists_max_image _ (fun y : Point => x.val.dot y.val) (finiteModelSites k) (existsSeed k)
  have b := hx x.val _ high
  have e := (seedBounds k hs).1
  have d : x.val.dot x.val+s.val.dot s.val-2*x.val.dot s.val =
      (x.val.x-s.val.x)^2+(x.val.y-s.val.y)^2+(x.val.z-s.val.z)^2 := by unfold V.dot; ring
  have a := sq_nonneg (x.val.x-s.val.x)
  have c := sq_nonneg (x.val.y-s.val.y)
  have g := sq_nonneg (x.val.z-s.val.z)
  refine ⟨by linarith only [a,c,g,d,b,e],?_⟩
  intro eq
  have xa : x.val.x=s.val.x := by nlinarith only [a,c,g,d,b,e,eq]
  have ya : x.val.y=s.val.y := by nlinarith only [a,c,g,d,b,e,eq]
  have za : x.val.z=s.val.z := by nlinarith only [a,c,g,d,b,e,eq]
  have same : x=s := flat_inj (Prod.ext xa (Prod.ext ya za))
  exact same ▸ hs

theorem modelProduct (k : Kind) {x y : Point} (hx : x ∈ solid k) (hy : y ∈ solid k) :
    leastProduct k ≤ x.val.dot y.val := by
  have lower {z : Point} (hz : z ∈ solid k) (n : V) (mn : ∀ p, seed k p → leastProduct k ≤ n.dot p.val) :
      leastProduct k ≤ n.dot z.val := by
    have e (p : Point) : (V.mk (-n.x) (-n.y) (-n.z)).dot p.val = -n.dot p.val := by unfold V.dot; ring
    have test := hz (V.mk (-n.x) (-n.y) (-n.z)) (-(leastProduct k)) (fun p hp => by rw [e]; exact neg_le_neg (mn _ hp))
    rw [e] at test; linarith
  apply lower hy
  intro p hp
  have swap (a b : V) : a.dot b=b.dot a := by unfold V.dot; ring
  rw [swap]
  exact lower hx _ (seedBounds k hp).2.1

theorem diameterFormula (k : Kind) : 0 < 1-7*rad k ∧ 0 < 1-7*leastProduct k ∧
    diameterSquared k = (1-7*leastProduct k)^2/(1-7*rad k)^2 := by
  cases k <;> norm_num [rad,leastProduct,denom,radiusNumerator,minimumProduct,diameterSquared]

theorem modelDiameter (k : Kind) {x y : Point} (hx : x ∈ solid k) (hy : y ∈ solid k) :
    coshSq x y ≤ diameterSquared k ∧ (coshSq x y = diameterSquared k → seed k x) := by
  obtain ⟨rd,_,formula⟩ := diameterFormula k
  have r := modelRadius k hx
  have t := modelRadius k hy
  have cross := modelProduct k hx hy
  let X := 1-7*x.val.dot x.val
  let Y := 1-7*y.val.dot y.val
  let R := 1-7*rad k
  let N := (1-7*x.val.dot y.val)^2
  let M := (1-7*leastProduct k)^2
  have hp : 0 < R := rd
  have hX : R ≤ X := by dsimp [R,X]; linarith [r.1]
  have hY : R ≤ Y := by dsimp [R,Y]; linarith [t.1]
  have nz : 0 < 1-7*x.val.dot y.val := by
    have d : 2*x.val.dot y.val ≤ x.val.dot x.val + y.val.dot y.val := by
      unfold V.dot; nlinarith [sq_nonneg (x.val.x-y.val.x),sq_nonneg (x.val.y-y.val.y),sq_nonneg (x.val.z-y.val.z)]
    linarith [x.property,y.property]
  have nm : N ≤ M := by
    apply pow_le_pow_left₀ nz.le _ 2; linarith only [cross]
  have bp : R^2 ≤ X*Y := by rw [pow_two]; exact mul_le_mul hX hY hp.le (hp.le.trans hX)
  have upper : N/(X*Y) ≤ M/R^2 :=
    div_le_div₀ (sq_nonneg _) nm (sq_pos_of_pos hp) bp
  rw [formula]
  refine ⟨upper,fun eq => r.2 (by
    by_contra ne
    have xx : R < X := by dsimp [R,X]; linarith only [lt_of_le_of_ne r.1 ne]
    have strict : R^2 < X*Y := by
      rw [pow_two]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos xx hY hp.le (hp.trans_le hY)
    have drop := div_lt_div_of_pos_left (sq_pos_of_pos nz) (sq_pos_of_pos hp) strict
    change N/(X*Y) = M/R^2 at eq
    exact (ne_of_lt (drop.trans_le (div_le_div_of_nonneg_right nm (sq_nonneg R)))) eq)⟩

theorem seedSolid {k : Kind} {p : Point} (h : seed k p) : p ∈ solid k := fun _ _ b => b p h
theorem diametralPartner (k : Kind) {x : Point} (hx : seed k x) :
    ∃ y ∈ solid k, coshSq x y = diameterSquared k := by
  obtain ⟨xr,_,y,hy,xy⟩ := seedBounds k hx
  refine ⟨y,seedSolid hy,?_⟩
  rw [coshSq,xy,xr,(seedBounds k hy).1,(diameterFormula k).2.2,pow_two (1-7*rad k)]

theorem diameterInj : Function.Injective diameterSquared := by
  intro a b e
  cases a <;> cases b <;> first | rfl | norm_num [diameterSquared] at e

/-- Recover both the type and the vertex set of any congruent copy using
only its intrinsic diameter and its diameter endpoints. -/
theorem intrinsicCorners {A : Cell} {k : Kind} {g : Motion} (copy : modelCopy A k g)
    (j : Kind) (x : Point) : corner j A x ↔ j=k ∧ x ∈ g.toEquiv '' {p | seed k p} := by
  constructor
  · rintro ⟨s,sc,y,hy,rfl⟩
    have order {a b : Kind} {v w : Motion} (ca : modelCopy A a v) (cb : modelCopy A b w) :
        diameterSquared a ≤ diameterSquared b := by
      obtain ⟨p,hp⟩ := existsSeed a
      obtain ⟨q,hq,eq⟩ := diametralPartner a hp
      have place (z : Point) (hz : z ∈ solid a) : w.toEquiv.symm (v.toEquiv z) ∈ solid b := by
        have im : v.toEquiv z ∈ A := ca ▸ ⟨_,hz,rfl⟩
        rw [cb] at im; simpa using im
      have r := (modelDiameter b (place p (seedSolid hp)) (place q hq)).1
      change coshSq (w.inv.toEquiv _) (w.inv.toEquiv _) ≤ diameterSquared b at r
      rwa [w.inv.metric,v.metric,eq] at r
    have eq := diameterInj (le_antisymm (order sc copy) (order copy sc))
    subst j; refine ⟨rfl,?_⟩
    obtain ⟨z,hz,dist⟩ := diametralPartner k hy
    have place (p : Point) (mem : p ∈ solid k) : g.toEquiv.symm (s.toEquiv p) ∈ solid k := by
      have im : s.toEquiv p ∈ A := sc ▸ ⟨_,mem,rfl⟩
      rw [copy] at im; simpa using im
    have d : coshSq (g.toEquiv.symm (s.toEquiv y)) (g.toEquiv.symm (s.toEquiv z)) = diameterSquared k := by
      change coshSq (g.inv.toEquiv _) (g.inv.toEquiv _) = _; rw [g.inv.metric,s.metric,dist]
    exact ⟨_,(modelDiameter k (place y (seedSolid hy)) (place z hz)).2 d,g.toEquiv.apply_symm_apply _⟩
  · rintro ⟨rfl,y,hy,rfl⟩; exact ⟨g,copy,y,hy,rfl⟩
#print axioms modelDiameter
#print axioms intrinsicCorners
end Census.Geometry
