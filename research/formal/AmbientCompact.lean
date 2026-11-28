import Cocompact
import Covering
import Mathlib.Topology.MetricSpace.Isometry

namespace Census.Geometry
open Set Metric
def xyz (a : V) : Triple := (a.x,a.y,a.z)
def vec (t : Triple) : V := ⟨t.1,t.2.1,t.2.2⟩
def flat (a : Point) := xyz a.val

theorem flat_inj : Function.Injective flat := by
  rintro ⟨⟨a,b,c⟩,ha⟩ ⟨⟨d,e,f⟩,hb⟩ h
  simpa [flat,xyz] using h

/-- The product metric on coordinates metrizes the Klein topology. -/
noncomputable instance pointCoordinates : MetricSpace Point :=
  MetricSpace.induced flat flat_inj inferInstance
theorem flatContinuous : Continuous flat := (MetricSpace.isometry_induced flat flat_inj).continuous

theorem continuousCosh (a : Point) : Continuous (coshSq a) := by
  have cx : Continuous (fun b : Point => b.val.x) := continuous_fst.comp flatContinuous
  have cy : Continuous (fun b : Point => b.val.y) := continuous_fst.comp (continuous_snd.comp flatContinuous)
  have cz : Continuous (fun b : Point => b.val.z) := continuous_snd.comp (continuous_snd.comp flatContinuous)
  apply Continuous.div
  · unfold V.dot
    fun_prop
  · unfold V.dot
    fun_prop
  · intro b
    exact mul_ne_zero (ne_of_gt (sub_pos.mpr a.property)) (ne_of_gt (sub_pos.mpr b.property))

theorem selfCosh (a : Point) : coshSq a a = 1 := by
  simp [coshSq,pow_two,ne_of_gt (sub_pos.mpr a.property)]

theorem coordinateBound (a b : Point) :
    1 + 7*((a.val.x-b.val.x)^2 + (a.val.y-b.val.y)^2 + (a.val.z-b.val.z)^2) ≤ coshSq a b := by
  let u := 1-7*a.val.dot a.val
  let v := 1-7*b.val.dot b.val
  let w := difference b.val a.val
  have hu : 0<u := sub_pos.mpr a.property
  have hv : 0<v := sub_pos.mpr b.property
  have vv : v ≤ 1 := by dsimp [v,V.dot]; nlinarith [sq_nonneg b.val.x,sq_nonneg b.val.y,sq_nonneg b.val.z]
  have nonneg : 0 ≤ w.dot w := by dsimp [V.dot]; nlinarith [sq_nonneg w.x,sq_nonneg w.y,sq_nonneg w.z]
  have ident : (1 - 7*a.val.dot b.val)^2 = u*v + 7*u*(w.dot w) + 49*(a.val.dot w)^2 := by
    dsimp [u,v,w,difference,V.dot]; ring
  have norm : (a.val.x-b.val.x)^2+(a.val.y-b.val.y)^2+(a.val.z-b.val.z)^2 = w.dot w := by
    dsimp [w,difference,V.dot]; ring
  rw [norm]
  apply (le_div_iff₀ (mul_pos hu hv)).mpr
  rw [ident]
  nlinarith only [mul_nonneg (mul_nonneg (le_of_lt hu) nonneg) (sub_nonneg.mpr vv),sq_nonneg (a.val.dot w)]

theorem Motion.continuous (g : Motion) : Continuous g.toEquiv := by
  apply Metric.continuous_iff.mpr
  intro a ε he
  obtain ⟨δ,hd,near⟩ := Metric.continuous_iff.mp (continuousCosh a) a (ε^2) (sq_pos_of_pos he)
  refine ⟨δ,hd,fun b hb => ?_⟩
  have small := near b hb
  rw [selfCosh,Real.dist_eq] at small
  have cb := coordinateBound (g.toEquiv a) (g.toEquiv b)
  rw [g.metric] at cb
  have upper := (abs_lt.mp small).2
  change max |(g.toEquiv b).val.x-(g.toEquiv a).val.x|
    (max |(g.toEquiv b).val.y-(g.toEquiv a).val.y| |(g.toEquiv b).val.z-(g.toEquiv a).val.z|) < ε
  have coord {x y : ℝ} (h : (x-y)^2 < ε^2) : |y-x| < ε := by
    rw [abs_lt]; constructor <;> nlinarith only [h,he] 
  have x := sq_nonneg ((g.toEquiv a).val.x-(g.toEquiv b).val.x)
  have y := sq_nonneg ((g.toEquiv a).val.y-(g.toEquiv b).val.y)
  have z := sq_nonneg ((g.toEquiv a).val.z-(g.toEquiv b).val.z)
  exact max_lt (coord (by nlinarith)) (max_lt (coord (by nlinarith)) (coord (by nlinarith)))

def carrier (k : Kind) : Set Triple := {q | ∀ n : V, ∀ b : ℝ,
  (∀ y, seed k y → n.dot y.val ≤ b) → n.dot (vec q) ≤ b}

theorem carrierClosed (k : Kind) : IsClosed (carrier k) := by
  let H (n : V) (b : ℝ) : Set Triple := {q | n.dot (vec q) ≤ b}
  have eq : carrier k = ⋂ (n : V) (b : ℝ) (_ : ∀ y, seed k y → n.dot y.val ≤ b), H n b := by
    ext; simp [carrier,H]
  rw [eq]
  apply isClosed_iInter; intro n
  apply isClosed_iInter; intro b
  apply isClosed_iInter; intro _
  apply isClosed_le _ continuous_const
  unfold V.dot vec
  fun_prop

theorem seedBound (k : Kind) {y : Point} (h : seed k y) : y.val.dot y.val ≤ 5/36 := by
  obtain ⟨a,ha,hy⟩ := h
  have sb (j : Kind) : (sites j).all (fun a => decide (36 * ip a a ≤ 5 * zDen j ^ 2)) = true := by
    cases j <;> decide +kernel
  have raw := of_decide_eq_true (List.all_eq_true.mp (sb k) a ha)
  have bound : (36:ℝ) * (ip a a : ℝ) ≤ 5 * (zDen k : ℝ)^2 := by exact_mod_cast raw
  rw [hy,dotCoord]
  rw [denominatorCast] at bound
  apply (div_le_iff₀ (sq_pos_of_pos (denomPositive k))).mpr
  linarith

theorem carrierBound (k : Kind) {t : Triple} (h : t ∈ carrier k) :
    (vec t).dot (vec t) ≤ 5/36 := by
  let q := vec t
  have bound := h q ((q.dot q + 5/36)/2) (by
    intro y hy
    have b := seedBound k hy
    dsimp [V.dot] at b ⊢
    nlinarith [sq_nonneg (q.x-y.val.x),sq_nonneg (q.y-y.val.y),sq_nonneg (q.z-y.val.z)])
  change q.dot q ≤ (q.dot q+5/36)/2 at bound
  linarith

theorem carrierCompact (k : Kind) : IsCompact (carrier k) := by
  apply (isCompact_Icc (α:=Triple) (a:=(-1,-1,-1)) (b:=(1,1,1))).of_isClosed_subset (carrierClosed k)
  intro q hq
  have bd := carrierBound k hq
  dsimp [vec,V.dot] at bd
  have qx := sq_nonneg q.1
  have qy := sq_nonneg q.2.1
  have qz := sq_nonneg q.2.2
  change (-1 ≤ q.1 ∧ -1 ≤ q.2.1 ∧ -1 ≤ q.2.2) ∧ q.1 ≤ 1 ∧ q.2.1 ≤ 1 ∧ q.2.2 ≤ 1
  have unit {t : ℝ} (ht : t^2 < 1) : -1 < t ∧ t < 1 := by
    constructor <;> by_contra! hn
    · nlinarith only [ht,mul_nonneg_of_nonpos_of_nonpos (show t+1≤0 by linarith) (show t-1≤0 by linarith)]
    · nlinarith only [ht,mul_nonneg (show 0≤t-1 by linarith) (show 0≤t+1 by linarith)]
  have hx := unit (t:=q.1) (by nlinarith)
  have hy := unit (t:=q.2.1) (by nlinarith)
  have hz := unit (t:=q.2.2) (by nlinarith)
  exact ⟨⟨hx.1.le,hy.1.le,hz.1.le⟩,hx.2.le,hy.2.le,hz.2.le⟩

noncomputable def embedCarrier (k : Kind) (q : carrier k) : Point :=
  ⟨vec q.val,by have := carrierBound k q.property; linarith⟩

theorem compactSolid (k : Kind) : IsCompact (solid k) := by
  have eq : solid k = Set.range (embedCarrier k) := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨flat p,hp⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      exact p.property
  rw [eq]
  haveI : CompactSpace (carrier k) := isCompact_iff_compactSpace.mp (carrierCompact k)
  apply isCompact_range
  apply Metric.continuous_iff.mpr
  intro b ε hε
  exact ⟨ε,hε,fun _ h => h⟩

theorem compactCell (X : Tiling) {c : Cell} (hc : c ∈ X.val) : IsCompact c := by
  obtain ⟨k,g,h⟩ := X.property.models c hc
  rw [h]
  exact (compactSolid k).image g.continuous

theorem compactOrbitRepresentatives (X : Tiling) {o : Point} (ho : site X.val o) :
    IsCompact (starAt X o) ∧ ∀ x, ∃ g : Motion, maps g X.val X.val ∧ g.toEquiv x ∈ starAt X o :=
  compactFundamentalStar X ho (fun _ hc => compactCell X hc)

def pointOrbits (X : Tiling) : Setoid Point where
  r a b := ∃ g : Motion, maps g X.val X.val ∧ g.toEquiv a = b
  iseqv := by
    constructor
    · intro a; exact ⟨Motion.id,maps_id _,rfl⟩
    · rintro a b ⟨g,gm,rfl⟩
      exact ⟨g.inv,maps_inv gm,g.toEquiv.symm_apply_apply a⟩
    · rintro a b c ⟨g,gm,rfl⟩ ⟨f,fm,rfl⟩
      exact ⟨g.then f,maps_then gm fm,rfl⟩

/-- An unconditional geometric result for the stated family. The Klein ball
modulo the full group of cell-preserving ambient motions is compact. -/
theorem fullSymmetryCocompact (X : Tiling) : CompactSpace (Quotient (pointOrbits X)) := by
  obtain ⟨c,hc,_⟩ := X.property.covers origin
  obtain ⟨k,o,corner⟩ := cellHasCorner X hc
  obtain ⟨compact,cover⟩ := compactOrbitRepresentatives X (o:=o) ⟨c,hc,k,corner⟩
  let q := Quotient.mk (pointOrbits X)
  have eq : q '' starAt X o = univ := by
    apply eq_univ_of_forall
    intro a
    induction a using Quotient.inductionOn with | _ x =>
      obtain ⟨g,gm,hx⟩ := cover x
      exact ⟨g.toEquiv x,hx,Quotient.sound ((pointOrbits X).symm ⟨g,gm,rfl⟩)⟩
  apply isCompact_univ_iff.mp
  rw [← eq]
  exact compact.image continuous_quotient_mk'

#print axioms fullSymmetryCocompact

#print axioms Motion.continuous
#print axioms compactOrbitRepresentatives
end Census.Geometry
