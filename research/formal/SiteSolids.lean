import ProjectiveHull
import SiteChart

namespace Census.SiteSolids
open Geometry Projective SiteFan
instance : Inhabited Kind := ⟨.tetra⟩
instance : Inhabited Placement := ⟨⟨0,0,0,0,0⟩⟩
def matrix (rows : Array (Array Int)) : M4 := fun i j => (rows[i.val]!)[j.val]!
structure Setup (I : Type*) where
  fan : Data I
  kind : I → Kind
  place : I → Placement

variable {I : Type*} (F : Setup I)
namespace Setup

def simTest (a : M4) (m : Int) := decide (0 < m ∧ 0 < a 3 3 ∧
  ∀ i j, gram a i j = if i=j then m*weight i else 0)
def forward (f : I) := simTest (F.place f).forward (F.place f).factor
def backward (f : I) := simTest (F.place f).backward (F.place f).inverseFactor
def products (f : I) := let p := F.place f; decide (p.product ≠ 0 ∧
    (∀ i j, prod p.backward p.forward i j = if i=j then p.product else 0) ∧
    (∀ i j, prod p.forward p.backward i j = if i=j then p.product else 0))
def evalN (v : Links.V) (x : Z4) := v.1*x 0+v.2.1*x 1+v.2.2*x 2
def spatial (x : Z4) : Links.V := (x 0,x 1,x 2)
def atRay (r : Links.V) (x : Z4) := 24*x 0 = r.1*x 3 ∧
  24*x 1 = r.2.1*x 3 ∧ 24*x 2 = r.2.2*x 3
instance (r x) : Decidable (atRay r x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def side (f : I) (k : Fin 3) (z : Z3) :=
  let g := F.fan.across f k
  let x := rawImage (F.place f) (F.kind f) z
  evalN (F.fan.normal g) x * F.fan.height f ≤ evalN (F.fan.normal f) x * F.fan.height g
instance (f k z) : Decidable (side F f k z) := Int.decLe _ _

def seeds (f : I) := let zs := sites (F.kind f); let x := rawImage (F.place f) (F.kind f)
  zs.all (fun z => decide (∀ k, F.side f k z)) &&
  zs.any (fun z => spatial (x z) == (0,0,0)) &&
  decide (∀ k, zs.any (fun z => decide (atRay (F.fan.ray f k) (x z))) = true)

structure Valid : Prop where
  motions : ∀ f, (F.place f).Valid
  sides : ∀ f z, z ∈ sites (F.kind f) → ∀ k, F.side f k z
  center : ∀ f, ∃ z ∈ sites (F.kind f), spatial (rawImage (F.place f) (F.kind f) z) = (0,0,0)
  neighbors : ∀ f k, ∃ z ∈ sites (F.kind f), atRay (F.fan.ray f k) (rawImage (F.place f) (F.kind f) z)

end Setup
open Setup

private theorem sim_ok {a m} (h : simTest a m = true) : Sim a m := by
  obtain ⟨hp,hf,hg⟩ := of_decide_eq_true h
  exact ⟨hp,hg,hf⟩

theorem certify (F : Setup (Fin 56))
    (a : (List.finRange 56).all F.forward = true) (b : (List.finRange 56).all F.backward = true)
    (c : (List.finRange 56).all F.products = true) (d : (List.finRange 56).all F.seeds = true) :
    F.Valid := by
  have all {q : Fin 56 → Bool} (v : (List.finRange 56).all q = true) (f : Fin 56) :=
    List.all_eq_true.mp v f (List.mem_finRange f)
  have sv (f : Fin 56) := (Bool.and_eq_true_iff.mp (all d f))
  constructor
  · intro f
    obtain ⟨pn,pl,pr⟩ := of_decide_eq_true (all c f)
    exact ⟨sim_ok (all a f),sim_ok (all b f),pn,pl,pr⟩
  · intro f z hz
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (sv f).1).1 z hz)
  · intro f
    obtain ⟨z,hz,he⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (sv f).1).2
    exact ⟨z,hz,of_decide_eq_true (by simpa using he)⟩
  · intro f k
    obtain ⟨z,hz,he⟩ := List.any_eq_true.mp ((of_decide_eq_true (sv f).2) k)
    exact ⟨z,hz,of_decide_eq_true he⟩

variable {F}
noncomputable def motion (v : F.Valid) (f : I) := (F.place f).motion (v.motions f)
def cell (g : I → Motion) (kind : I → Kind) (f : I) : Cell := (g f).toEquiv '' solid (kind f)
def placedSeeds (v : F.Valid) (f : I) : Set Point := (motion v f).toEquiv '' {x | seed (F.kind f) x}

theorem cellHull (v : F.Valid) (f : I) : cell (motion v) F.kind f = hull (placedSeeds v f) := by
  unfold cell placedSeeds motion; rw [solid_hull,image_hull]

theorem transformed {f : I} (v : F.Valid) (z : Z3) (hz : z ∈ sites (F.kind f)) :
    let q := rawImage (F.place f) (F.kind f) z
    let p := (motion v f).toEquiv (placedSite _ z hz)
    flat p = ((q 0 : ℝ)/q 3,(q 1 : ℝ)/q 3,(q 2 : ℝ)/q 3) := by
  apply Prod.ext (placedHom (v.motions f) _ z hz 0)
  exact Prod.ext (placedHom (v.motions f) _ z hz 1) (placedHom (v.motions f) _ z hz 2)

theorem seed_zero (v : F.Valid) (f : I) : origin ∈ placedSeeds v f := by
  obtain ⟨z,hz,eq⟩ := v.center f
  refine ⟨placedSite _ z hz,⟨z,hz,rfl⟩,flat_inj ?_⟩
  rw [transformed v z hz]
  simp only [Setup.spatial,Prod.mk.injEq] at eq
  rw [eq.1,eq.2.1,eq.2.2]; simp [flat,xyz,origin]

theorem seed_ray (v : F.Valid) (f : I) (i : Fin 3) :
    ∃ p ∈ placedSeeds v f, flat p = (1/24 : ℝ) • F.fan.v f i := by
  obtain ⟨z,hz,e⟩ := v.neighbors f i
  refine ⟨(motion v f).toEquiv (placedSite _ z hz),⟨_,⟨z,hz,rfl⟩,rfl⟩,?_⟩
  rw [transformed v z hz]
  obtain ⟨a,b,c⟩ := e
  have ht := rawTime_pos (v.motions f) _ z hz
  have aux (s t n : Int) (pos : 0 < n) (h : 24*s=t*n) :
      (s : ℝ)/n = (1/24 : ℝ)*t := by
    apply (div_eq_iff (ne_of_gt (by exact_mod_cast pos : (0:ℝ)<n))).mpr
    have eq : (24:ℝ)*s = (t:ℝ)*n := by exact_mod_cast h
    linarith
  exact Prod.ext (aux _ _ _ ht a) (Prod.ext (aux _ _ _ ht b) (aux _ _ _ ht c))

noncomputable def plane (F : Data I) (g : I) : R4 :=
  let n := SiteFan.castV (F.normal g)
  four (n.1/F.height g) (n.2.1/F.height g) (n.2.2/F.height g) 0

theorem linear_plane (A : Data I) (g : I) (p : Point) :
    linear (plane A g) (hom p.val) = A.score g (flat p) := by
  simp [affineLinear,plane,four,Data.score,SiteFan.dot,Geometry.V.dot,flat,xyz]; ring

theorem score_seed (v : F.Valid) (f g : I) (z : Z3) (hz : z ∈ sites (F.kind f)) :
    let q := rawImage (F.place f) (F.kind f) z
    F.fan.score g (flat ((motion v f).toEquiv (placedSite _ z hz))) =
    (evalN (F.fan.normal g) q : ℝ) / (q 3 * (F.fan.height g : ℝ)) := by
  rw [transformed v z hz]
  simp [Data.score,SiteFan.dot,castV,evalN]; ring

theorem insideCone (v : F.Valid) (h : F.fan.Certificate) (f : I) {x : Point}
    (hx : x ∈ cell (motion v) F.kind f) : flat x ∈ F.fan.cone f := by
  rw [cellHull] at hx
  intro i
  let g := F.fan.across f i
  let l : R4 := fun j => plane F.fan g j - plane F.fan f j
  have le (p : Point) : linear l (hom p.val) = F.fan.score g (flat p) - F.fan.score f (flat p) := by
    rw [← linear_plane,← linear_plane]
    simp [linear,l,sub_mul,Finset.sum_sub_distrib]
  have res := hx l (by
    rintro _ ⟨y,⟨z,hz,hy⟩,rfl⟩
    have e : y = placedSite _ z hz := Subtype.ext hy
    subst y
    rw [le,sub_nonpos,score_seed,score_seed]
    have t := rawTime_pos (v.motions f) _ z hz
    have a := h.positive f
    have b := h.positive g
    have raw := v.sides f z hz i
    unfold side at raw
    rw [div_le_div_iff₀ (mul_pos (by exact_mod_cast t) (by exact_mod_cast b))
      (mul_pos (by exact_mod_cast t) (by exact_mod_cast a))]
    have raw' : (evalN (F.fan.normal g) (rawImage (F.place f) (F.kind f) z) : ℝ) * F.fan.height f ≤
        (evalN (F.fan.normal f) (rawImage (F.place f) (F.kind f) z) : ℝ) * F.fan.height g := by exact_mod_cast raw
    nlinarith only [mul_nonneg (by exact_mod_cast t.le : (0:ℝ) ≤ rawImage (F.place f) (F.kind f) z 3) (sub_nonneg.mpr raw')])
  rw [le,sub_nonpos] at res
  have gap := Data.neighborGap h f i (flat x)
  exact nonneg_of_mul_nonneg_left (gap ▸ sub_nonneg.mpr res)
    (sub_pos.mpr (Data.score_lt h (h.opposite f i)))

end Census.SiteSolids
