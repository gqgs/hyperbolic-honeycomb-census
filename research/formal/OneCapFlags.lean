import OneCapAction
import KleinFlagSimplex
import FlagRankTables

/-! The 56 canonical ordered Klein flag tetrahedra for the two endpoints.
All four rank changes match the full opposite triangular panel, preserve
the other ranked subfaces there, and place the omitted vertex strictly
across that panel. -/
namespace Census.OneCap
open Geometry Projective Set SiteSolids KleinFlagSimplex
set_option maxRecDepth 80000
set_option maxHeartbeats 0

def simplex (q : Fin 56) : KleinFlagSimplex.Data := ⟨corners q,adjoint q,factor q⟩

private def simplexOK (q : Fin 56) := decide (
  (∀ j, 0 < corners q j 3) ∧
  (∀ j, 7*((corners q j 0)^2+(corners q j 1)^2+(corners q j 2)^2) < (corners q j 3)^2) ∧
  0 < factor q ∧
  (∀ i j, prod (adjoint q) (simplex q).W i j = if i=j then factor q else 0) ∧
  (∀ i j, prod (simplex q).W (adjoint q) i j = if i=j then factor q else 0))
private theorem simplexChecked (q : Fin 56) : simplexOK q = true := by fin_cases q <;> decide +kernel

theorem validSimplex (q : Fin 56) : (simplex q).Valid := by
  obtain ⟨f,m,pos,l,r⟩ := of_decide_eq_true (simplexChecked q)
  exact ⟨f,m,pos,l,r⟩

theorem simplex_valid (q : Fin 56) : (simplex q).Valid := validSimplex q

noncomputable def vertex (q : Fin 56) (j : Fin 4) := (simplex q).point (validSimplex q) j

def carried (e : Fin 2) (q : Fin 56) (r j : Fin 4) : Z4 :=
  imv (shiftMat e q r) (corners (next e q r) j)
private def cornerOK (q : Fin 56) := decide (∀ e r,
  (∀ j, j ≠ r → samePlace (carried e q r j) (corners q j)) ∧
  0 < carried e q r r 3 ∧ (∑ k, adjoint q r k * carried e q r r k) < 0)
private theorem cornerChecked (q : Fin 56) : cornerOK q = true := by fin_cases q <;> decide +kernel

theorem common_vertex (e : Fin 2) (q : Fin 56) (r j : Fin 4) (ne : j ≠ r) :
    ((system e).shift r q).val (vertex (next e q r) j) = vertex q j :=
  (simplex _).map_point (validSimplex _) (validSimplex _) (validPlacement _) j j
    (((of_decide_eq_true (cornerChecked q)) e r).1 j ne).2

theorem opposite_corner (e : Fin 2) (q : Fin 56) (r : Fin 4) :
    (simplex q).side r (((system e).shift r q).val (vertex (next e q r) r)) < 0 := by
  let x := vertex (next e q r) r
  let z := ((system e).shift r q).val x
  let v := carried e q r r
  have info := ((of_decide_eq_true (cornerChecked q)) e r).2
  have hx : PrimalOrbit.Represents x (corners (next e q r) r) :=
    ⟨(validSimplex _).future _,fun j => congrFun ((simplex _).point_hom (validSimplex _) r) j⟩
  have rep : PrimalOrbit.Represents z v :=
    PrimalOrbit.represents_act (sim (index e q r)) hx ⟨info.1,fun j => rfl⟩
  have eq : (simplex q).side r z = ((∑ k, adjoint q r k * v k : Int) : ℝ) / (v 3 : ℝ) := by
    change (∑ k, (adjoint q r k:ℝ)*hom z.val k) = _
    simp_rw [rep.2]
    push_cast
    simp only [div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  change (simplex q).side r z < 0
  rw [eq]
  exact div_neg_of_neg_of_pos (by exact_mod_cast info.2) (by exact_mod_cast rep.1)

noncomputable def models (e : Fin 2) : FlagDevelopment.Models (system e) where
  act := frames.subtype
  metric := fun g => g.property
  proto q := (simplex q).body
  compact q := (simplex q).compact (validSimplex _)
  connected q := (simplex q).connected (validSimplex _)
  facet r q := (simplex q).panel r
  closedFacet r q := (simplex q).closedPanel r
  inside r q := (simplex q).insidePanel r
  nonempty r q := (simplex q).nonemptyPanel (validSimplex _) r
  facetMatch r q := (simplex _).image_panel (validSimplex _) (validSimplex _) (validPlacement _) r
    (common_vertex e q r)

theorem ridgeMatch (e : Fin 2) : (models e).RidgeMatch :=
  fun r t q => (simplex _).image_ridge (validSimplex _) (validSimplex _) (validPlacement _) r t
    (common_vertex e q r)

theorem noCommon (e : Fin 2) (q : Fin 56) (z : Point) (hz : z ∈ (models e).proto q) :
    ∃ r, z ∉ (models e).facet r q := (simplex q).noCommon (validSimplex _) z hz

/-- Every adjacent pair, including a rank move fixing its printed state,
has exactly its designated triangular facet in common. -/
theorem adjacent_inter (e : Fin 2) (q : Fin 56) (r : Fin 4) :
    (simplex q).body ∩ ((system e).shift r q).val '' (simplex (next e q r)).body = (simplex q).panel r := by
  let n := next e q r
  let m := ((system e).shift r q).val
  have hullEq : m '' (simplex n).body = hull (m '' range (vertex n)) := by
    rw [(simplex n).body_hull (validSimplex n)]
    exact image_hull (validPlacement (index e q r)) _
  have on (j : Fin 4) : (simplex q).side r (m (vertex n j)) ≤ 0 := by
    by_cases eq : j=r
    · subst j
      exact (opposite_corner e q r).le
    · rw [show m (vertex n j) = vertex q j from common_vertex e q r j eq]
      exact (((simplex q).point_on_panel (validSimplex q) r j).mpr eq).2.le
  have panelEq : m '' (simplex n).panel r = (simplex q).panel r := (models e).facetMatch r q
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    change x ∈ m '' (simplex n).body at hy
    rw [hullEq] at hy
    exact ⟨hx,le_antisymm (hy _ (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩; exact on j)) (hx r)⟩
  · intro hx
    refine ⟨hx.1,?_⟩
    rw [← panelEq] at hx
    exact image_mono ((simplex n).insidePanel r) hx

#print axioms adjacent_inter
#print axioms validSimplex
#print axioms common_vertex
#print axioms opposite_corner
#print axioms models
#print axioms ridgeMatch
end Census.OneCap
