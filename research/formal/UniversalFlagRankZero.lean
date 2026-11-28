import UniversalPhysicalFlags
import GeometricEdgeRank

/-! Rank-zero continuation of the reached tetrahedra satisfies the intrinsic
metric edge-turn test. All comparisons are made on integer columns in the
seven common gauges before any global frame is applied. -/
namespace Census.UniversalSite
open Geometry Projective PrimalOrbit RegisterGauge EndpointRegister Recovery
open OneCap.Physical (ip4)

private def originCol : Z4 := four 0 0 0 1
private theorem originRep : Represents origin originCol := by
  apply represents_flat.mpr
  exact ⟨by decide,by norm_num [flat,xyz,origin,SiteSolids.keyPoint,originCol,four]⟩

private def score (u v : Z4) : ℚ :=
  ((ip4 u v : ℚ)^2) / ((ip4 u u : ℚ) * (ip4 v v : ℚ))

private theorem to_score {x y : Point} {u v : Z4} (hx : Represents x u) (hy : Represents y v) :
    coshSq x y = (score u v : ℝ) := by
  rw [OneCap.Physical.score_homogeneous hx.2 hy.2 hx.1 hy.1]
  simp [score]

private def into (k : Fin 32) (i : Fin 3) := imv (matrixAt k) (neighborColumn (target k) i)

private def test0 (k : Fin 32) : Prop :=
  tagKind (target k) = tagKind (source k) ∧
  SiteSolids.samePlace (imv (matrixAt k) originCol) (neighborColumn (source k) 0) ∧
  SiteSolids.samePlace (into k 0) originCol ∧
  ∀ i : Fin 3, i≠0 →
    let b := neighborColumn (source k) 0
    let c := neighborColumn (source k) i
    let d := into k i
    0<d 3 ∧ score originCol d = score b c ∧
      ((score b c=64 ∧ score c d=1) ∨ (score b c=225 ∧ score c d=64) ∨ (score b c=484 ∧ score c d=841))

private instance (k : Fin 32) : Decidable (test0 k) := by unfold test0; infer_instance
private theorem checked0 : ∀ k : Fin 32, direction k=0 → test0 k := by decide +kernel

private theorem in_gauge (k : Fin 32) (hk : direction k=0) :
    tagKind (target k)=tagKind (source k) ∧ (isometry k).val origin=localNeighbor (source k) 0 ∧
    (isometry k).val (localNeighbor (target k) 0)=origin ∧
    ∀ i : Fin 3, i≠0 → Edge.Turn origin (localNeighbor (source k) 0) (localNeighbor (source k) i)
      ((isometry k).val (localNeighbor (target k) i)) := by
  obtain ⟨kind,root,head,turn⟩ := checked0 k hk
  refine ⟨kind,represents_unique (represents_act (sim k) originRep root) (neighbor_represents _ _),
    represents_unique (represents_act (sim k) (neighbor_represents _ _) head) originRep,?_⟩
  intro i hi
  obtain ⟨pos,dist,alt⟩ := turn i hi
  have hp : Represents ((isometry k).val (localNeighbor (target k) i)) (into k i) :=
    represents_act (sim k) (neighbor_represents _ _) ⟨pos,fun _ => rfl⟩
  unfold Edge.Turn
  rw [to_score originRep hp,to_score (neighbor_represents _ _) (neighbor_represents _ _),
    to_score (neighbor_represents _ _) hp]
  exact_mod_cast And.intro dist alt

theorem physicalFlag_zero {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)
    {q : Fin p.n} (u : (system hp a).Lift q) :
    physicalFlag hp a ((system hp a).rank q 0 u) = Edge.next (physicalFlag hp a u) := by
  let k := key a 0 u.val.1
  obtain ⟨s,r,t⟩ := allowed hp a 0 u.val.1
  change source k = stateType u.val.1 at s
  change direction k = 0 at r
  change target k = stateType (a.rank 0 u.val.1) at t
  obtain ⟨kind,root,head,turn⟩ := in_gauge k r
  simp only [s,t] at kind root head turn
  apply Edge.determinism _ (Edge.across _)
  refine ⟨kind,hold hp a u 0 (by decide),congrArg u.val.2.val root,congrArg u.val.2.val head,?_⟩
  intro i hi
  exact (Edge.transport ((models hp a).motion u.val.2) _ _ _ _).mpr (turn i hi)

#print axioms physicalFlag_zero
end Census.UniversalSite
