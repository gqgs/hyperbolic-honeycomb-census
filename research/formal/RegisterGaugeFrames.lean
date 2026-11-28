import RegisterGaugeTypes
import OneCapFlags
import KleinFlagCoordinates

/-! The ordered rank-0..3 simplex and directed right-gauge isometry for
every valid endpoint of every supplied problem. Geometric matching uses the
physical one-cap coordinates in the seven common ordered metric gauges. -/
namespace Census.RegisterGauge
open Geometry Projective SiteSolids EndpointRegister Set
set_option maxRecDepth 50000
set_option maxHeartbeats 0

abbrev proto (t : Fin 7) := OneCap.simplex (representative t)
theorem validProto (t : Fin 7) : (proto t).Valid := OneCap.validSimplex _
noncomputable abbrev point (t : Fin 7) (j : Fin 4) := OneCap.vertex (representative t) j

theorem prototype_tag : ∀ t : Fin 7, slot p0_0.tags (representative t).val = t.val := by decide +kernel

private def matrixOK (k : Fin 32) := decide (0 < factor k ∧ 0 < matrixAt k 3 3 ∧ productFactor k ≠ 0 ∧
    (∀ i j : Fin 4, gram (matrixAt k) i j = if i=j then factor k*weight i else 0) ∧
    (∀ i j : Fin 4, prod (matrixAt (reverse k)) (matrixAt k) i j = if i=j then productFactor k else 0) ∧
    (∀ i j : Fin 4, prod (matrixAt k) (matrixAt (reverse k)) i j = if i=j then productFactor k else 0))
private theorem matrixCert (k : Fin 32) : matrixOK k = true := by fin_cases k <;> decide +kernel

theorem sim (k : Fin 32) : Sim (matrixAt k) (factor k) := by
  obtain ⟨pos,time,_,gram,_,_⟩ := of_decide_eq_true (matrixCert k)
  exact ⟨pos,gram,time⟩
theorem placement_valid (k : Fin 32) : (placement k).Valid := by
  obtain ⟨_,_,nz,_,left,right⟩ := of_decide_eq_true (matrixCert k)
  exact ⟨sim k,sim (reverse k),nz,left,right⟩

noncomputable def isometry (k : Fin 32) : OneCap.Frame :=
  ⟨((placement k).motion (placement_valid k)).toEquiv,((placement k).motion (placement_valid k)).metric⟩

theorem reverseIso (k : Fin 32) : isometry (reverse k) = (isometry k)⁻¹ := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rfl

def carried (k : Fin 32) (j : Fin 4) := imv (matrixAt k) ((proto (target k)).corners j)
private def pairOK (k : Fin 32) := decide (
    (∀ j, j ≠ direction k → samePlace (carried k j) ((proto (source k)).corners j)) ∧
    0 < carried k (direction k) 3 ∧ imv (proto (source k)).adj (carried k (direction k)) (direction k) < 0)
private theorem pairCert (k : Fin 32) : pairOK k = true := by fin_cases k <;> decide +kernel

theorem sameCorner (k : Fin 32) (j : Fin 4) (h : j ≠ direction k) :
    (isometry k).val (point (target k) j) = point (source k) j :=
  (proto _).map_point (validProto _) (validProto _) (placement_valid k) j j
    (((of_decide_eq_true (pairCert k)).1 j h).2)

theorem otherSide (k : Fin 32) :
    (proto (source k)).side (direction k) ((isometry k).val (point (target k) (direction k))) < 0 := by
  let j := direction k
  let v := carried k j
  let x := point (target k) j
  have h := (of_decide_eq_true (pairCert k)).2
  have repx : PrimalOrbit.Represents x ((proto (target k)).corners j) :=
    ⟨(validProto _).future _,fun i => congrFun ((proto _).point_hom (validProto _) j) i⟩
  have rep : PrimalOrbit.Represents ((isometry k).val x) v :=
    PrimalOrbit.represents_act (sim k) repx ⟨h.1,fun _ => rfl⟩
  rw [(proto _).side_represents _ _ v rep.2]
  exact div_neg_of_neg_of_pos (by exact_mod_cast h.2) (by exact_mod_cast h.1)

variable {p : Problem} {endWord : Nat}

def key (a : Accepted p endWord) (r : Fin 4) (x : Fin p.n) :=
  index (stateType x) r (stateType (a.rank r x))

theorem key_reversed (hp : p ∈ suppliedTables) (a : Accepted p endWord) (r : Fin 4) (x : Fin p.n) :
    key a r (a.rank r x) = reverse (key a r x) := by
  change index _ r (stateType (a.rank r (a.rank r x))) = _
  rw [a.rank_back r x]
  exact reverseIndex (allowed hp a r x)

noncomputable def system (hp : p ∈ suppliedTables) (a : Accepted p endWord) :
    EndpointContinuation.System (Fin p.n) (Fin 4) OneCap.Frame :=
  a.withShifts (fun r x => isometry (key a r x))
    (fun r x => (congrArg isometry (key_reversed hp a r x)).trans (reverseIso _))

theorem shift_lifts (hp : p ∈ suppliedTables) (a : Accepted p endWord) (r : Fin 4) (x : Fin p.n) :
    ResidueFan.Lifts (matrixAt (key a r x)) (((system hp a).shift r x).val) :=
  ResidueFan.lifts_act (sim _) (fun _ => rfl)

theorem common_vertex (hp : p ∈ suppliedTables) (a : Accepted p endWord) (r : Fin 4) (x : Fin p.n)
    (j : Fin 4) (ne : j ≠ r) :
    ((system hp a).shift r x).val (point (stateType (a.rank r x)) j) = point (stateType x) j := by
  obtain ⟨s,d,t⟩ := allowed hp a r x
  change source (key a r x) = _ at s
  change direction (key a r x) = _ at d
  change target (key a r x) = _ at t
  simpa only [s,t] using sameCorner (key a r x) j (fun h => ne (h.trans d))

theorem opposite_corner (hp : p ∈ suppliedTables) (a : Accepted p endWord) (r : Fin 4) (x : Fin p.n) :
    (proto (stateType x)).side r
      (((system hp a).shift r x).val (point (stateType (a.rank r x)) r)) < 0 := by
  obtain ⟨s,d,t⟩ := allowed hp a r x
  change source (key a r x) = _ at s
  change direction (key a r x) = _ at d
  change target (key a r x) = _ at t
  simpa only [s,d,t] using otherSide (key a r x)

noncomputable def models (hp : p ∈ suppliedTables) (a : Accepted p endWord) :
    FlagDevelopment.Models (system hp a) where
  act := OneCap.frames.subtype
  metric := fun g => g.property
  proto x := (proto (stateType x)).body
  compact x := (proto _).compact (validProto (stateType x))
  connected x := (proto _).connected (validProto (stateType x))
  facet r x := (proto (stateType x)).panel r
  closedFacet r x := (proto (stateType x)).closedPanel r
  inside r x := (proto (stateType x)).insidePanel r
  nonempty r x := (proto (stateType x)).nonemptyPanel (validProto _) r
  facetMatch r x := (proto _).image_panel (validProto _) (validProto _) (placement_valid (key a r x)) r
    (common_vertex hp a r x)

theorem ridgeMatch (hp : p ∈ suppliedTables) (a : Accepted p endWord) : (models hp a).RidgeMatch :=
  fun r u x => (proto _).image_ridge (validProto _) (validProto _) (placement_valid (key a r x)) r u
    (common_vertex hp a r x)

theorem noCommon (hp : p ∈ suppliedTables) (a : Accepted p endWord) (x : Fin p.n)
    (z : Point) (hz : z ∈ (models hp a).proto x) : ∃ r, z ∉ (models hp a).facet r x :=
  (proto _).noCommon (validProto _) z hz

/-- Even on a registered loop, two glued tetrahedra meet exactly in the
designated panel as subsets of the ambient Klein ball. -/
theorem adjacent_inter (hp : p ∈ suppliedTables) (a : Accepted p endWord) (r : Fin 4) (q : Fin p.n) :
    (proto (stateType q)).body ∩ ((system hp a).shift r q).val '' (proto (stateType (a.rank r q))).body =
      (proto (stateType q)).panel r := by
  let t := stateType q
  let n := stateType (a.rank r q)
  let m := ((system hp a).shift r q).val
  have hullEq : m '' (proto n).body = hull (m '' range (point n)) := by
    rw [(proto n).body_hull (validProto n)]
    exact image_hull (placement_valid (key a r q)) _
  have on (j : Fin 4) : (proto t).side r (m (point n j)) ≤ 0 := by
    by_cases eq : j=r
    · subst j
      exact (opposite_corner hp a r q).le
    · rw [show m (point n j) = point t j from common_vertex hp a r q j eq]
      exact (((proto t).point_on_panel (validProto t) r j).mpr eq).2.le
  have panelEq : m '' (proto n).panel r = (proto t).panel r := (models hp a).facetMatch r q
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    change x ∈ m '' (proto n).body at hy
    rw [hullEq] at hy
    exact ⟨hx,le_antisymm (hy _ (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩; exact on j)) (hx r)⟩
  · intro hx
    refine ⟨hx.1,?_⟩
    rw [← panelEq] at hx
    exact image_mono ((proto n).insidePanel r) hx

#print axioms adjacent_inter
#print axioms system
#print axioms shift_lifts
#print axioms opposite_corner
#print axioms models
#print axioms ridgeMatch
end Census.RegisterGauge
