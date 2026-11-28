import FlagRankTables
import FlagVertexCover

/-! A finite certificate at each of the four vertices of a representative
flag. The paired-frame and coordinate equalities identify the table with the
actual endpoint system. All remaining geometric tests are between finitely
many integer rows and finite rank words. -/
namespace Census.FlagVertexStars
open Geometry Projective Set FlagDevelopment FlagDevelopment.Models EndpointContinuation
open FlagStarArithmetic KleinFlagSimplex VertexConeCover
variable {Q G : Type*} [Group G] {A : System Q (Fin 4) G} {M : Models A} {q : Q}

structure Patch (M : Models A) (u : A.Lift q) (a : Fin 4) (J : Type*) where
  label : J → A.Lift q
  root : J
  base : label root = u
  simplex : J → Data
  frame : Motion
  body : ∀ j, M.body (label j) = frame.toEquiv '' (simplex j).body
  side : ∀ j r, M.side r (label j) = frame.toEquiv '' (simplex j).panel r
  closedRanks : ∀ j r, r ≠ a → ∃ k, A.rank q r (label j) = label k
  apex : Point
  apexZero : ∀ j (r : Other a), (simplex j).side r.val apex = 0
  cover : CoverTest simplex a
  clip : ∀ j, ClipTest (simplex root) (simplex j) a
  path : J → J → List (Fin 4)
  ends : ∀ j k, finish (label j) (path j k) = label k
  forced : ∀ j k, ∀ r ∈ path j k,
    PanelTest (simplex j) (simplex k) a r

namespace Patch
variable {u : A.Lift q} {a : Fin 4} {J : Type*} (T : Patch M u a J)
include T

theorem contactOfOverlap (strata : M.PreservesStrata q) (j k : J) {x : Point}
    (hj : x ∈ M.body (T.label j)) (hk : x ∈ M.body (T.label k)) :
    x ∈ M.contact (T.label j) (T.label k) := by
  rw [← T.ends j k]
  apply M.traceSound
  apply (M.trace_iff strata _ _ hj).mpr
  intro r hr
  rw [T.side]
  let z := T.frame.toEquiv.symm x
  have back (p : J) (hp : x ∈ M.body (T.label p)) : z ∈ (T.simplex p).body := by
    rw [T.body] at hp
    change T.frame.toEquiv.symm x ∈ _
    obtain ⟨y,hy,ey⟩ := hp
    simpa only [← ey,Equiv.symm_apply_apply] using hy
  exact ⟨z,(T.forced j k r hr).forces (back _ hj) (back _ hk),T.frame.toEquiv.apply_symm_apply x⟩

/-- The finite residue really bounds galleries of arbitrary length through
a point away from the facet opposite the chosen vertex. -/
theorem labelsIncluded (W : M.Window u) (strata : M.PreservesStrata q) {x : Point}
    (outside : x ∉ M.side a u) {v : A.Lift q} (linked : x ∈ M.contact u v) :
    ∃ j, T.label j = v := by
  obtain ⟨w,_,eq,h⟩ := W.exhaustive M linked
  have allowed : ∀ r ∈ w, r ≠ a := by
    intro r hr e
    exact outside (e ▸ (M.trace_iff strata u w linked.1).mp h r hr)
  have follow (s : List (Fin 4)) (hs : ∀ r ∈ s, r ≠ a) (i : J) :
      ∃ j, T.label j = finish (T.label i) s := by
    induction s generalizing i with
    | nil => exact ⟨i,rfl⟩
    | cons r s ih =>
      obtain ⟨k,e⟩ := T.closedRanks i r (hs r List.mem_cons_self)
      simpa only [finish,e] using ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) k
  simpa only [T.base,eq] using follow w allowed T.root

/-- One vertex certificate treats the relative interior of every incident
face having strictly positive coefficient at that vertex. Nonincident
closed cones can be discarded on an open neighborhood, and in each
remaining cone the fourth barycentric inequality stays strict. -/
theorem nearPoint [Finite J] (windows : ∀ v : A.Lift q, M.Window v) (strata : M.PreservesStrata q)
    {x : Point} (hx : x ∈ M.body u) (outside : x ∉ M.side a u) :
    let P := M.panels windows
    x ∈ interior (P.star u x) ∧ ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ j ∈ P.labels u x, ∀ k ∈ P.labels u x, ∀ y ∈ U, y ∈ P.body j → y ∈ P.body k → y ∈ P.contact j k := by
  classical
  letI : Nonempty J := ⟨T.root⟩
  let P := M.panels windows
  change x ∈ interior (P.star u x) ∧ _
  let H : Point ≃ₜ Point := ⟨T.frame.toEquiv,T.frame.continuous,T.frame.inv.continuous⟩
  let z := H.symm x
  have ez : T.frame.toEquiv z = x := H.apply_symm_apply x
  have rootBody : z ∈ (T.simplex T.root).body := by
    have hm : x ∈ T.frame.toEquiv '' (T.simplex T.root).body := (T.body T.root) ▸ (T.base.symm ▸ hx)
    change T.frame.toEquiv.symm x ∈ _
    obtain ⟨y,hy,ey⟩ := hm
    simpa only [← ey,Equiv.symm_apply_apply] using hy
  have positive : 0 < (T.simplex T.root).side a z := by
    refine lt_of_le_of_ne (rootBody a) ?_
    intro e
    apply outside
    rw [← T.base,T.side]
    exact ⟨z,⟨rootBody,e.symm⟩,ez⟩
  let V (j : J) : Set Point := if z ∈ tangent (T.simplex j) a then
      {z | 0 < (T.simplex j).side a z} else (tangent (T.simplex j) a)ᶜ
  have op (j : J) : IsOpen (V j) := by
    dsimp [V]
    split
    · exact isOpen_lt continuous_const ((T.simplex j).continuous_side a)
    · exact (closedTangent _ _).isOpen_compl
  have has (j : J) : z ∈ V j := by
    dsimp [V]
    split
    · rename_i inc; exact (T.clip j).propagate rootBody positive inc
    · assumption
  let U := ⋂ j, V j
  have openU : IsOpen U := isOpen_iInter_of_finite op
  have memU : z ∈ U := mem_iInter.mpr has
  have moved : x ∈ H '' U := ⟨z,memU,ez⟩
  constructor
  · apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset ((H.isOpenMap _ openU).mem_nhds moved) ?_
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨j,sector⟩ := T.cover.covers T.apex T.apexZero y
    have vy := mem_iInter.mp (show y ∈ ⋂ t, V t from hy) j
    have resident : z ∈ tangent (T.simplex j) a := by
      by_contra mis
      exact (show y ∉ tangent (T.simplex j) a by simpa [V,mis] using vy) sector
    have py : H y ∈ M.body (T.label j) := by
      rw [T.body]; refine ⟨y,bodyOfTangent _ _ sector ?_,rfl⟩
      exact le_of_lt (show 0 < (T.simplex j).side a y by simpa [V,resident] using vy)
    have px : x ∈ M.body (T.label j) := by
      rw [T.body]; exact ⟨z,bodyOfTangent _ _ resident ((T.clip j).propagate rootBody positive resident).le,ez⟩
    have hlink : x ∈ M.contact u (T.label j) := by
      simpa only [T.base] using T.contactOfOverlap strata T.root j (T.base.symm ▸ hx) px
    exact mem_iUnion.mpr ⟨⟨T.label j,hlink⟩,py⟩
  · refine ⟨univ,isOpen_univ,mem_univ x,?_⟩
    intro j hj k hk y _ hjy hky
    obtain ⟨j,rfl⟩ := T.labelsIncluded (windows u) strata outside hj
    obtain ⟨k,rfl⟩ := T.labelsIncluded (windows u) strata outside hk
    exact T.contactOfOverlap strata j k hjy hky
end Patch

theorem atLabel {u : A.Lift q} (windows : ∀ v : A.Lift q, M.Window v)
    (strata : M.PreservesStrata q) (empty : ∀ x ∈ M.body u, ∃ a, x ∉ M.side a u)
    {J : Fin 4 → Type*} [∀ a, Finite (J a)] (tests : ∀ a, Patch M u a (J a)) :
    (M.panels windows).AtLabel u := by
  intro x hx
  obtain ⟨a,ha⟩ := empty x hx
  exact (tests a).nearPoint windows strata hx ha

#print axioms atLabel
end Census.FlagVertexStars
