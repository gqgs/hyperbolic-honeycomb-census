import ProjectiveHull
/-! A finitely checkable cover of a three-dimensional real vector space by
polyhedral cones. A tree subdivides a coordinate octant; each split inserts
a positive integral combination of two rays. A leaf checks all three rays
against the three active facet rows of a single placed tetrahedron. -/
namespace Census.VertexConeCover
open Geometry Projective
abbrev Ray := Fin 3 → Int
abbrev Vec := Fin 3 → ℝ
def axis (i : Fin 3) (s : Bool) : Ray := fun j => if j=i then (if s then 1 else -1) else 0
def between (a b : Int) (u v : Ray) : Ray := fun i => a*u i + b*v i
def dotI (n u : Ray) : Int := ∑ i, n i * u i
noncomputable def dotR (n : Ray) (x : Vec) : ℝ := ∑ i, (n i : ℝ)*x i
def InCone (u v w : Ray) (x : Vec) := ∃ a b c : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧
  ∀ i, x i = a*(u i : ℝ)+b*(v i : ℝ)+c*(w i : ℝ)

theorem linear_nonneg {u v w : Ray} {x : Vec} (hx : InCone u v w x) (n : Ray)
    (hu : 0≤dotI n u) (hv : 0≤dotI n v) (hw : 0≤dotI n w) : 0≤dotR n x := by
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := hx
  have e : dotR n x = a*(dotI n u:ℝ)+b*(dotI n v:ℝ)+c*(dotI n w:ℝ) := by
    simp only [dotR,dotI,Int.cast_sum,Int.cast_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [eq]
    ring
  rw [e]
  exact add_nonneg (add_nonneg (mul_nonneg ha (by exact_mod_cast hu))
    (mul_nonneg hb (by exact_mod_cast hv))) (mul_nonneg hc (by exact_mod_cast hw))

theorem subdivide {u v w : Ray} {x : Vec} (hx : InCone u v w x) (a b : Int) (ha : 0<a) (hb : 0<b) :
    InCone u (between a b u v) w x ∨ InCone (between a b u v) v w x := by
  obtain ⟨s,t,c,hs,ht,hc,e⟩ := hx
  have pa : (0:ℝ)<a := by exact_mod_cast ha
  have pb : (0:ℝ)<b := by exact_mod_cast hb
  by_cases cmp : s/(a:ℝ) ≤ t/b
  · right
    have bnd := (le_div_iff₀ pb).mp cmp
    refine ⟨s/a,t-(s/a)*b,c,div_nonneg hs pa.le,sub_nonneg.mpr bnd,hc,?_⟩
    intro i
    simp only [e,between,Int.cast_add,Int.cast_mul]
    field_simp [pa.ne']
    ring
  · left
    have bnd := (le_div_iff₀ pa).mp (le_of_not_ge cmp)
    refine ⟨s-(t/b)*a,t/b,c,sub_nonneg.mpr bnd,div_nonneg ht pb.le,hc,?_⟩
    intro i
    simp only [e,between,Int.cast_add,Int.cast_mul]
    field_simp [pb.ne']
    ring

inductive Tree {J H : Type*} (normal : J → H → Ray) : Ray → Ray → Ray → Prop
  | leaf (j : J) {u v w} (good : ∀ k, 0≤dotI (normal j k) u ∧
      0≤dotI (normal j k) v ∧ 0≤dotI (normal j k) w) : Tree normal u v w
  | split {u v w} (a b : Int) (ha : 0<a) (hb : 0<b)
      (left : Tree normal u (between a b u v) w)
      (right : Tree normal (between a b u v) v w) : Tree normal u v w
  | splitTo {u v w m} (a b g : Int) (ha : 0<a) (hb : 0<b) (hg : 0<g)
      (eq : between a b u v = fun i => g*m i)
      (left : Tree normal u m w) (right : Tree normal m v w) : Tree normal u v w
  | rotate {u v w} (t : Tree normal v w u) : Tree normal u v w

theorem Tree.sound {J H : Type*} {normal : J → H → Ray} {u v w : Ray}
    (t : Tree normal u v w) {x : Vec} (hx : InCone u v w x) : ∃ j, ∀ k, 0≤dotR (normal j k) x := by
  induction t with
  | leaf j good => exact ⟨j,fun k => linear_nonneg hx _ (good k).1 (good k).2.1 (good k).2.2⟩
  | split a b ha hb _ _ ihL ihR => exact (subdivide hx a b ha hb).elim ihL ihR
  | splitTo a b g ha hb hg eq _ _ ihL ihR =>
    rcases subdivide hx a b ha hb with left | right
    · obtain ⟨s,t,c,hs,ht,hc,e⟩ := left
      apply ihL
      refine ⟨s,t*g,c,hs,mul_nonneg ht (by exact_mod_cast hg.le),hc,?_⟩
      intro i
      simpa only [eq,Int.cast_mul,mul_assoc] using e i
    · obtain ⟨s,t,c,hs,ht,hc,e⟩ := right
      apply ihR
      refine ⟨s*g,t,c,mul_nonneg hs (by exact_mod_cast hg.le),ht,hc,?_⟩
      intro i
      simpa only [eq,Int.cast_mul,mul_assoc] using e i
  | rotate t ih =>
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := hx
    exact ih ⟨b,c,a,hb,hc,ha,fun i => by rw [e]; ring⟩

def Octants {J H : Type*} (n : J → H → Ray) := ∀ s : Fin 3 → Bool,
  Tree n (axis 0 (s 0)) (axis 1 (s 1)) (axis 2 (s 2))

theorem Octants.covers {J H : Type*} {n : J → H → Ray} (t : Octants n) (x : Vec) :
    ∃ j, ∀ k, 0≤dotR (n j k) x := by
  classical
  let s (i : Fin 3) := decide (0≤x i)
  apply (t s).sound
  refine ⟨|x 0|,|x 1|,|x 2|,abs_nonneg _,abs_nonneg _,abs_nonneg _,?_⟩
  have sign (i : Fin 3) : x i = |x i| * (if s i then (1:ℝ) else -1) := by
    by_cases h : 0≤x i <;> simp [s,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
  intro i
  fin_cases i <;> simpa [axis,apply_ite Int.cast] using sign _

#print axioms Octants.covers
end Census.VertexConeCover
