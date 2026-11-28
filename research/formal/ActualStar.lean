import SiteSolids

namespace Census.SiteSolids
open Geometry Projective SiteFan Set

variable {I : Type*} {F : Setup I}

private theorem expandDot {A : Data I} (h : A.Certificate) (f : I) (n x : XYZ) :
    dot n x = ∑ k, A.coeff f x k * dot n (A.v f k) := by
  have hd : det (A.v f 0) (A.v f 1) (A.v f 2) ≠ 0 := by
    unfold Data.v; rw [cast_det]; exact_mod_cast h.independent f
  rw [Fin.sum_univ_three]
  simp only [Data.coeff,triple,Fin.isValue,ite_true,ite_false,show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
  field_simp [hd]
  unfold det dot
  ring

private theorem affine' (l : R4) (x : Point) :
    linear l (hom x.val) = l 3 + dot (l 0,l 1,l 2) (flat x) := by
  rw [affineLinear]; simp [flat,xyz,Geometry.V.dot,dot,add_comm]

private theorem dotScale (n x : XYZ) (t : ℝ) : dot n (t • x) = t * dot n x := by
  change _ * (t * _) + _ * (t * _) + _ * (t * _) = _
  unfold dot; ring

def nearSite (A : Data I) : Set Point :=
  ⋂ f, {x | ∑ k, 24 * A.coeff f (flat x) k < 1}

theorem near_open [Finite I] (A : Data I) : IsOpen (nearSite A) := by
  apply isOpen_iInter_of_finite
  intro f
  apply isOpen_lt _ continuous_const
  apply continuous_finset_sum
  intro k _
  apply continuous_const.mul
  have h : Continuous (fun x : XYZ => A.coeff f x k) := by
    unfold Data.coeff triple
    split_ifs <;> unfold det <;> fun_prop
  exact h.comp flatContinuous

theorem origin_near (A : Data I) : origin ∈ nearSite A := by
  apply mem_iInter.mpr; intro f
  have z (k : Fin 3) : A.coeff f (flat origin) k = 0 := by
    unfold Data.coeff triple; split_ifs <;> simp [flat,xyz,origin,det]
  simp [z]

/-- The four certified corners span a positive simplex inside the actual solid.
Each supporting halfspace of the solid contains every point of this simplex. -/
theorem nearInside (v : F.Valid) (h : F.fan.Certificate) (f : I) {x : Point}
    (hx : flat x ∈ F.fan.cone f) (hu : x ∈ nearSite F.fan) :
    x ∈ cell (motion v) F.kind f := by
  rw [cellHull]
  intro l all
  let n : XYZ := (l 0,l 1,l 2)
  have root := all origin (seed_zero v f)
  rw [affine'] at root
  have root' : l 3 ≤ 0 := by simpa [flat,xyz,origin,dot] using root
  have ray (k : Fin 3) : l 3 + (1/24 : ℝ) * dot n (F.fan.v f k) ≤ 0 := by
    obtain ⟨p,hp,eq⟩ := seed_ray v f k
    have a := all p hp
    rwa [affine',eq,dotScale] at a
  have weight := Finset.sum_nonpos (s := Finset.univ) (fun k _ =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (hx k)) (ray k))
  have small : ∑ k, 24*F.fan.coeff f (flat x) k < 1 := mem_iInter.mp hu f
  have extra := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr small.le) root'
  have eq := expandDot h f n (flat x)
  rw [affine']
  change l 3 + dot n (flat x) ≤ 0
  rw [eq]
  rw [Fin.sum_univ_three] at weight extra ⊢
  linarith only [weight,extra]

/-- Distinct labels have distinct solids. A neighbor site in one label violates
a support inequality for the other, even away from the chosen neighborhood. -/
theorem cells_distinct (v : F.Valid) (h : F.fan.Certificate) :
    Function.Injective (cell (motion v) F.kind) := by
  intro f g eq
  by_contra ne
  let k := F.fan.next f g
  obtain ⟨p,hp,pval⟩ := seed_ray v f k
  have cp : p ∈ cell (motion v) F.kind f := by
    rw [cellHull]; exact fun l hs => hs p hp
  rw [eq] at cp
  have bound := (Data.mem_cone_iff_max h g _).mp (insideCone v h g cp) f
  rw [pval] at bound
  have scale (i : I) : F.fan.score i ((1/24 : ℝ) • F.fan.v f k) =
      (1/24 : ℝ)*F.fan.score i (F.fan.v f k) := by
    unfold Data.score; rw [dotScale]; ring
  rw [scale,scale,Data.score_eq h (h.own f k)] at bound
  linarith [Data.score_lt h (h.separates f g ne)]

abbrev Sectors {X : Type*} (D : I → Set X) := (f : I) × D f
def SideSeam {X : Type*} (A : Data I) (u : X → XYZ) (D : I → Set X) (a b : Sectors D) :=
  a.2.val = b.2.val ∧ ∃ k, b.1 = A.across a.1 k ∧ A.coeff a.1 (u a.2.val) k = 0
abbrev SectorsGlued {X : Type*} (A : Data I) (u : X → XYZ) (D : I → Set X) :=
  Quot (SideSeam A u D)

def actualDomains (g : I → Motion) (ks : I → Kind) (U : Set Point) (i : I) :
    Set U := {x | x.val ∈ cell g ks i}

def ChartFor (F : Setup I) (g : I → Motion) (U : Set Point) : Prop :=
  IsOpen U ∧ origin ∈ U ∧
    Function.Injective (cell g F.kind) ∧
    (∀ i, origin ∈ (g i).toEquiv '' {x | seed (F.kind i) x}) ∧
    (∀ i (x : U), x.val ∈ cell g F.kind i ↔ flat x.val ∈ F.fan.cone i) ∧
    ∃ e : SectorsGlued F.fan (fun x : U => flat x.val) (actualDomains g F.kind U) ≃ₜ U,
      ∀ a, e (Quot.mk _ a) = a.2.val

def Realized (F : Setup I) : Prop := ∃ g U, ChartFor F g U

theorem placedChart [Fintype I] [Nonempty I] (h : F.fan.Certificate) (v : F.Valid) :
    ChartFor F (motion v) (nearSite F.fan) := by
  let U := nearSite F.fan
  let g := motion v
  have sector (i : I) (x : U) : x.val ∈ cell g F.kind i ↔ flat x.val ∈ F.fan.cone i :=
    ⟨insideCone v h i,fun m => nearInside v h i m x.property⟩
  refine ⟨near_open _,origin_near _,cells_distinct v h,seed_zero v,sector,?_⟩
  have eq : actualDomains g F.kind U = fun i => (fun x : U => flat x.val) ⁻¹' F.fan.cone i := by
    funext i; ext x; exact sector i x
  rw [eq]
  exact ⟨Data.kleinChart h U,fun _ => rfl⟩

theorem actualStar [Fintype I] [Nonempty I] (h : F.fan.Certificate) (v : F.Valid) :
    Realized F := ⟨_,_,placedChart h v⟩

/-- The open chart reaches every point short of each adjacent vertex along
its radial edge. This also describes its size in the actual Klein coordinates. -/
theorem radial_edge {A : Data I} (h : A.Certificate) (i : I) (k : Fin 3) (p : Point)
    (t : ℝ) (lo : 0 ≤ t) (hi : t < 1) (eq : flat p = (t/24) • A.v i k) : p ∈ nearSite A := by
  apply mem_iInter.mpr
  intro f
  change ∑ j, 24*A.coeff f (flat p) j < 1
  have sc := Data.expand_score h f f (flat p)
  simp only [Data.score_eq h (h.own f _),mul_one] at sc
  rw [← Finset.mul_sum,← sc,eq]
  have scaled : A.score f ((t/24) • A.v i k) = (t/24)*A.score f (A.v i k) := by
    unfold Data.score; rw [dotScale]; ring
  rw [scaled]
  linarith [mul_le_mul_of_nonneg_left (Data.score_ray h i f k) lo]

#print axioms actualStar
#print axioms radial_edge
end Census.SiteSolids
