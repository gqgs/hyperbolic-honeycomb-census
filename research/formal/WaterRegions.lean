import WaterWindow
import Mathlib.Topology.LocallyFinite
namespace Census.Waterman
open Set Geometry Metric

def region (s : Site) : Set Point := {p | ∀ z : Site, cost p s ≤ cost p z}

theorem cost_cont (s : Site) : Continuous (fun x : Point => cost x s) := by
  have h : Continuous (fun x : T ℝ => (s.val.2 : ℝ)-7*dot x (castT s.val.1)) := by unfold dot; fun_prop
  simpa [cost,liftPoint,pair,castH] using h.comp flatContinuous

theorem closedRegion (s : Site) : IsClosed (region s) := by
  have e : region s = ⋂ z : Site, {p | cost p s ≤ cost p z} := by ext; simp [region]
  rw [e]; exact isClosed_iInter fun z => isClosed_le (cost_cont _) (cost_cont _)

theorem finiteHeight (N : Int) : {s : Site | s.val.2 ≤ N}.Finite := by
  let box := Icc ((-N,-N,-N),-N) ((N,N,N),N)
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply (Set.finite_Icc _ _ : box.Finite).subset
  rintro _ ⟨s,h,rfl⟩
  change s.val.2 ≤ N at h
  have pos := s.property.2.1
  have eq := s.property.1
  unfold pair dot at eq
  have bound (x y z t : Int) (q : t*t-7*(x*x+y*y+z*z)=1) (ht : 0<t) : -t ≤ x ∧ x ≤ t := by
    constructor <;> by_contra! b <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
  have A := bound _ _ _ _ eq pos
  have B := bound s.val.1.2.1 s.val.1.1 s.val.1.2.2 _ (by linarith only [eq]) pos
  have C := bound s.val.1.2.2 s.val.1.1 s.val.1.2.1 _ (by linarith only [eq]) pos
  change ((-N ≤ s.val.1.1 ∧ -N ≤ s.val.1.2.1 ∧ -N ≤ s.val.1.2.2) ∧ -N ≤ s.val.2) ∧ ((s.val.1.1 ≤ N ∧ s.val.1.2.1 ≤ N ∧ s.val.1.2.2 ≤ N) ∧ s.val.2 ≤ N)
  exact ⟨⟨⟨by omega,by omega,by omega⟩,by omega⟩,⟨⟨by omega,by omega,by omega⟩,h⟩⟩

noncomputable def speed (p : Point) := 7*dot (flat p) (flat p)
theorem speed_cont : Continuous speed := by
  exact (show Continuous (fun x : T ℝ => 7*dot x x) by unfold dot; fun_prop).comp flatContinuous

/-- On any such neighborhood only finitely many lattice sites can compete
with the origin. This also proves properness of the nearest-site search. -/
theorem cost_lower (p : Point) (s : Site) {q : ℝ} (hq : 0≤q) (h : speed p ≤ q^2) :
    (1-q)*(s.val.2 : ℝ) ≤ cost p s := by
  let a := castT s.val.1
  let t : ℝ := s.val.2
  have ht : 0<t := by dsimp [t]; exact_mod_cast s.property.2.1
  have hn : t*t-7*dot a a = 1 := by
    change pair (castH s.val) (castH s.val) = 1; rw [cast_pair,s.property.1]; norm_num
  have cs := cauchy (flat p) a
  have b := mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num : (0:ℝ) ≤ 7) (nn a))
  change 7*dot (flat p) (flat p) * (7*dot a a) ≤ _ at b
  have c : (7*dot (flat p) a)^2 ≤ (q*t)^2 := by
    nlinarith only [cs,b,congrArg (fun x : ℝ => q^2*x) hn,sq_nonneg q]
  change (1-q)*t ≤ 1*t-7*dot (flat p) a
  by_contra! bad
  have m : q*t < 7*dot (flat p) a := by linarith
  nlinarith only [mul_self_lt_mul_self (mul_nonneg hq ht.le) m,c]

theorem finNear (x : Point) : ∃ U : Set Point, IsOpen U ∧ x ∈ U ∧
    {s : Site | ∃ y ∈ U, cost y s ≤ 1}.Finite := by
  have inside : speed x < 1 := x.property
  let q := (1+speed x)/2
  have nnx : 0 ≤ speed x := mul_nonneg (by norm_num) (nn _)
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have less : q < 1 := by dsimp [q]; linarith
  have sq : speed x < q^2 := by dsimp [q]; nlinarith [sq_pos_of_pos (sub_pos.mpr inside)]
  obtain ⟨N,hN⟩ := exists_int_gt (1/(1-q))
  refine ⟨{y | speed y < q^2},isOpen_lt speed_cont continuous_const,sq,(finiteHeight N).subset ?_⟩
  rintro s ⟨y,hy,h⟩
  have b := (cost_lower y s hq (le_of_lt hy)).trans h
  have upper : (s.val.2 : ℝ) ≤ 1/(1-q) := (le_div_iff₀ (sub_pos.mpr less)).mpr (by linarith only [b])
  exact_mod_cast (upper.trans hN.le)

theorem regionCover (p : Point) : ∃ s, p ∈ region s := by
  classical
  obtain ⟨U,_,hp,fin⟩ := finNear p
  let S := {s : Site | cost p s ≤ 1}
  have fs : S.Finite := fin.subset (fun s h => ⟨p,hp,h⟩)
  have non : S.Nonempty := ⟨root,le_of_eq (cost_root p)⟩
  obtain ⟨s,hs,best⟩ := Set.exists_min_image S (cost p) fs non
  refine ⟨s,?_⟩
  intro z
  by_cases hz : z ∈ S
  · exact best _ hz
  · exact (show cost p s ≤ 1 from hs).trans (le_of_lt (lt_of_not_ge hz))

theorem localFinite : LocallyFinite region := by
  intro x
  obtain ⟨U,op,h,finite⟩ := finNear x
  refine ⟨U,op.mem_nhds h,finite.subset ?_⟩
  rintro s ⟨z,hr,hz⟩
  exact ⟨z,hz,(hr root).trans (cost_root z).le⟩

theorem equivRegion (u : Dir) (x : Point) (s : Site) :
    changeFrame u x ∈ region (step u s) ↔ x ∈ region s := by
  constructor
  · intro h z
    have le := h (step u z)
    rw [cost_step,cost_step] at le
    exact (mul_le_mul_iff_right₀ (scale_pos u x)).mp le
  · intro h z
    rw [← step_step u z,cost_step,cost_step]
    exact mul_le_mul_of_nonneg_left (h _) (scale_pos u x).le

theorem mirrorCost (u : Dir) (p : Point) (s : Site) :
    cost p (step u s) = cost p s + 7*((s.val.2 : ℝ)-dot (castT u.val) (castT s.val.1))*
      (1-dot (castT u.val) (flat p)) := by
  unfold cost
  rw [show castH (step u s).val = flip (castT u.val) (castH s.val) from cast_flip _ _]
  simp [flip,dot,pair,castH,liftPoint]; ring

theorem nearWindow (p : Point) (h : p ∈ region root) : Window (flat p) := by
  intro u
  have le := h (step u root)
  rw [mirrorCost,cost_root] at le
  simp [root,castT,dot] at le ⊢
  linarith

theorem win_min (p : Point) (hw : Window (flat p)) (s : Site) : cost p root ≤ cost p s := by
  by_cases eq : s = root
  · rw [eq]
  · obtain ⟨u,less⟩ := descending eq
    have small : s.val.2-dot u.val s.val.1 < 0 := by
      change s.val.2+7*(s.val.2-dot u.val s.val.1) < s.val.2 at less; omega
    have sg : (s.val.2 : ℝ)-dot (castT u.val) (castT s.val.1) ≤ 0 := by
      rw [cast_dot]; exact_mod_cast small.le
    have prev := win_min p hw (step u s)
    rw [mirrorCost] at prev
    linarith only [prev,mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 7) sg)
      (sub_nonneg.mpr (hw u))]
termination_by s.val.2.toNat
decreasing_by exact (Int.toNat_lt_toNat s.property.2.1).mpr less

theorem rootWindow (p : Point) : p ∈ region root ↔ Window (flat p) :=
  ⟨nearWindow p,fun h z => win_min p h z⟩

#print axioms regionCover
#print axioms localFinite
#print axioms rootWindow
end Census.Waterman
