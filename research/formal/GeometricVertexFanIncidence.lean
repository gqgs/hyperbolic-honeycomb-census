import GeometricSiteFanCounts
import GeometricSiteRational

/-! A geometric link vertex cannot lie in the relative interior of another
triangle edge. A cell whose radial cone contains an actual vertex direction
contains the whole physical edge and has that direction as one basis ray. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Set Orientation
variable {X : Tiling} {o : Point}

noncomputable def names (s : Node X o) := (three s.2.property.2).some
noncomputable def flag (s : Node X o) : AtSite X.val o := atNode s (names s)
noncomputable def basis (s : Node X o) := edgeBasis (flag s).val
theorem basis_point (s : Node X o) (j : Fin 3) :
    basis s j=edgeDir o (((names s) j).val) := edgeBasis_apply _ _

def closedCone (s : Node X o) : Set Triple := {d | ∀ j, 0≤(basis s).repr d j}

theorem cone_iff (s : Node X o) (d : Triple) : d∈closedCone s ↔ d∈coneAt o s.2.val :=
  (triangle (X:=X) (flag s).val d).symm

theorem basis_inside (s : Node X o) (i : Fin 3) : basis s i∈closedCone s := by
  intro j
  rw [Module.Basis.repr_self_apply]
  split <;> norm_num

private theorem touch (s t : Node X o) {u : Triple} (A : u∈closedCone s) (B : u∈closedCone t) :
    ∃ h : ℝ, 0<h ∧ ∃ p : Point, p∈s.2.val∩t.2.val ∧ flat p=flat o+h • u := by
  obtain ⟨hs,ps,ms⟩ := (cone_iff s u).mp A
  obtain ⟨ht,pt,mt⟩ := (cone_iff t u).mp B
  let k := min hs ht
  have pk : 0<k := lt_min ps pt
  obtain ⟨p,pa,e⟩ := at_smaller s pk (min_le_left _ _) ms
  obtain ⟨q,pb,d⟩ := at_smaller t pk (min_le_right _ _) mt
  exact ⟨k,pk,p,⟨pa,(flat_inj (e.trans d.symm)) ▸ pb⟩,e⟩

/-- This conclusion involves actual material endpoints, not just collinearity. -/
theorem contains_endpoint (s t : Node X o) (i : Fin 3) (hit : basis s i∈closedCone t) :
    ((names s) i).val∈t.2.val := by
  let y := ((names s) i).val
  have sy : y∈s.2.val := (corner_peak ((names s) i).property.1).1
  by_cases eq : s.2.val=t.2.val
  · exact eq ▸ sy
  obtain ⟨h,hp,p,mem,ep⟩ := touch s t (basis_inside s i) hit
  have contact : (s.2.val∩t.2.val).Nonempty := ⟨p,mem⟩
  obtain ⟨fac,_⟩ := (X.property.faceToFace _ s.2.property.1 _ t.2.property.1 eq).resolve_left contact.ne_empty
  obtain ⟨_,_,n,B,_,cut⟩ := fac
  let l := dotMap n
  have pOn : l (flat p)=B := ((Set.ext_iff.mp cut p).mp mem).2
  have oOn : l (flat o)=B := ((Set.ext_iff.mp cut o).mp ⟨(corner_peak s.2.property.2).1,(corner_peak t.2.property.2).1⟩).2
  rw [ep,map_add,map_smul,oOn] at pOn
  change B+h*l (basis s i)=B at pOn
  have nul : l (basis s i)=0 := (mul_eq_zero.mp (show h*l (basis s i)=0 by linarith only [pOn])).resolve_left hp.ne'
  rw [basis_point] at nul
  change l ((radius y*Real.sqrt 63)⁻¹ • (flat y-flat o))=0 at nul
  rw [map_smul,map_sub] at nul
  have yOn := sub_eq_zero.mp ((mul_eq_zero.mp nul).resolve_left (inv_ne_zero (mul_ne_zero (radius_pos y).ne' (by positivity))))
  exact ((Set.ext_iff.mp cut y).mpr ⟨sy,yOn.trans oOn⟩).2

theorem actual_incidence (s t : Node X o) (i : Fin 3) :
    basis s i∈closedCone t ↔ ∃ j : Fin 3, basis t j=basis s i := by
  constructor
  · intro h
    let y := ((names s) i).val
    have hy : site X.val y := ⟨s.2.val,s.2.property.1,s.1,((names s) i).property.1⟩
    obtain ⟨k,c⟩ := material_cell_at_site hy t.2.property.1 (contains_endpoint s t i h)
    obtain ⟨g,copy,_,_⟩ := t.2.property.2
    have kind := ((intrinsicCorners copy k y).mp c).1
    let n : Neighbors t.1 t.2.val o := ⟨y,kind ▸ c,((names s) i).property.2⟩
    obtain ⟨j,hj⟩ := (names t).surjective n
    exact ⟨j,(basis_point t j).trans ((congrArg (edgeDir o) (congrArg Subtype.val hj)).trans (basis_point s i).symm)⟩
  · rintro ⟨j,h⟩
    exact h ▸ basis_inside t j

#print axioms contains_endpoint
#print axioms actual_incidence
end Census.Geometry.Recovery.SiteSphere.VertexFan
