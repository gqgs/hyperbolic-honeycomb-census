import UniversalInventoryRealization
import GeometricFlagRanks

/-! Each reached tetrahedron canonically specifies the ordered three metric
edge neighbors of its coarse owner. The two internal rank moves act by the
two adjacent permutations, certified in all seven normalized gauges. -/
namespace Census.UniversalSite
open Geometry SiteSolids Projective PrimalOrbit Set RegisterGauge RegisterMarks EndpointRegister
open EndpointContinuation FlagDevelopment.Models
open OneCap.Physical (ordered_edge modelPoint ray)

noncomputable def localNeighbor (t : Fin 7) (i : Fin 3) : Point :=
  let h := ordered_edge (representative t) i
  modelPoint _ h.choose h.choose_spec.choose

private theorem local_flat (t : Fin 7) (i : Fin 3) :
    flat (localNeighbor t i) = (1/24:ℝ) • SiteFan.castV (ray (representative t) i) :=
  (ordered_edge (representative t) i).choose_spec.choose_spec.1

private theorem local_dist (t : Fin 7) (i : Fin 3) :
    coshSq origin (localNeighbor t i) = 64 :=
  (ordered_edge (representative t) i).choose_spec.choose_spec.2.1

private theorem local_seed (t : Fin 7) (i : Fin 3) :
    ∃ y, seed (tagKind t) y ∧
      (motion OneCap.Physical.physical (OneCap.Physical.owner (representative t))).toEquiv y = localNeighbor t i :=
  let h := ordered_edge (representative t) i
  ⟨placedSite _ h.choose h.choose_spec.choose,⟨_,h.choose_spec.choose,rfl⟩,rfl⟩

def neighborColumn (t : Fin 7) (i : Fin 3) : Z4 :=
  let d := ray (representative t) i
  four d.1 d.2.1 d.2.2 24

theorem neighbor_represents (t : Fin 7) (i : Fin 3) : Represents (localNeighbor t i) (neighborColumn t i) := by
  apply represents_flat.mpr
  refine ⟨by change (0:Int)<24; decide,?_⟩
  rw [local_flat]
  apply Prod.ext
  · change (1/24:ℝ)*((ray (representative t) i).1 : ℝ) = ((ray (representative t) i).1 : ℝ)/24
    ring
  · apply Prod.ext
    · change (1/24:ℝ)*((ray (representative t) i).2.1 : ℝ) = ((ray (representative t) i).2.1 : ℝ)/24
      ring
    · change (1/24:ℝ)*((ray (representative t) i).2.2 : ℝ) = ((ray (representative t) i).2.2 : ℝ)/24
      ring

private theorem local_injective (t : Fin 7) : Function.Injective (localNeighbor t) := by
  have sep : ∀ t : Fin 7, Function.Injective (ray (representative t)) := by decide +kernel
  intro i j h
  apply sep t
  have eq := (local_flat t i).symm.trans ((congrArg flat h).trans (local_flat t j))
  have cast : SiteFan.castV (ray (representative t) i) = SiteFan.castV (ray (representative t) j) :=
    (smul_right_inj (by norm_num : (1/24:ℝ) ≠ 0)).mp eq
  have h1 := congrArg Prod.fst cast
  have h2 := congrArg (fun z : SiteFan.XYZ => z.2.1) cast
  have h3 := congrArg (fun z : SiteFan.XYZ => z.2.2) cast
  dsimp only [SiteFan.castV] at h1 h2 h3
  exact Prod.ext (by exact_mod_cast h1) (Prod.ext (by exact_mod_cast h2) (by exact_mod_cast h3))

variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}

noncomputable def physicalFlag (u : (system hp a).Lift q) : Geometry.Flag (family hp a q) where
  kind := tagKind (stateType u.val.1)
  cell := owner hp a u
  x := u.val.2.val origin
  neighbor i := u.val.2.val (localNeighbor (stateType u.val.1) i)
  memberX := ⟨_,rfl⟩
  separate := u.val.2.val.injective.comp (local_injective _)
  edges i := (u.val.2.property _ _).trans (local_dist _ i)
  cornerFrame := by
    refine ⟨placement hp a u,owner_copy hp a u,?_,?_⟩
    · obtain ⟨y,hy,hit⟩ := seed_zero OneCap.Physical.physical (OneCap.Physical.owner (representative (stateType u.val.1)))
      exact ⟨y,hy,congrArg u.val.2.val hit⟩
    · intro i
      obtain ⟨y,hy,hit⟩ := local_seed (stateType u.val.1) i
      exact ⟨y,hy,congrArg u.val.2.val hit⟩

theorem physicalFlag_site (u : (system hp a).Lift q) : (physicalFlag hp a u).x = (ranked hp a).corner u 0 :=
  (root_corner hp a u).symm

def reordering (r : Fin 4) : Equiv.Perm (Fin 3) :=
  if r=1 then Equiv.swap 0 1 else Equiv.swap 1 2

private theorem movedCert : ∀ k : Fin 32, direction k = 1 ∨ direction k = 2 →
    tagKind (target k) = tagKind (source k) ∧ ∀ i : Fin 3,
    samePlace (imv (matrixAt k) (neighborColumn (target k) i)) (neighborColumn (source k) (reordering (direction k) i)) :=
  by decide +kernel

private theorem flag_eq {X : Family} {f h : Geometry.Flag X}
    (k : f.kind=h.kind) (c : f.cell=h.cell) (x : f.x=h.x) (n : ∀ i, f.neighbor i=h.neighbor i) : f=h := by
  have hf := funext n
  cases f; cases h; congr

theorem physicalFlag_internal (u : (system hp a).Lift q) (r : Fin 4) (hr : r=1 ∨ r=2) :
    physicalFlag hp a ((system hp a).rank q r u) = Recovery.reorder (reordering r) (physicalFlag hp a u) := by
  let k := key a r u.val.1
  obtain ⟨src,dir,dst⟩ := allowed hp a r u.val.1
  change source k=stateType u.val.1 at src
  change direction k=r at dir
  change target k=stateType (a.rank r u.val.1) at dst
  obtain ⟨kind,move⟩ := movedCert k (dir.symm ▸ hr)
  have non3 : r ≠ 3 := by rcases hr with h|h <;> rw [h] <;> decide
  have non0 : (0 : Fin 4) ≠ r := by rcases hr with h|h <;> rw [h] <;> decide
  apply flag_eq
  · change tagKind (stateType (a.rank r u.val.1)) = tagKind (stateType u.val.1)
    simpa only [src,dst] using kind
  · exact hold hp a u r non3
  · have h := (ranked hp a).held_corner u [r] 0 (by simpa using non0)
    exact (physicalFlag_site hp a _).trans (h.trans (physicalFlag_site hp a _).symm)
  · intro i
    apply congrArg u.val.2.val
    change (isometry k).val (localNeighbor (stateType (a.rank r u.val.1)) i) =
      localNeighbor (stateType u.val.1) (reordering r i)
    rw [←src,←dst,←dir]
    exact represents_unique (represents_act (sim k) (neighbor_represents _ _) (move i)) (neighbor_represents _ _)

def neighborCode (t : Fin 7) (i j : Fin 3) : Int :=
  (OneCap.Physical.ip4 (neighborColumn t i) (neighborColumn t j))^2

private theorem code_separates : ∀ t s : Fin 7, (∀ i j : Fin 3, neighborCode t i j=neighborCode s i j) → t=s :=
  by decide +kernel

private theorem local_code (t : Fin 7) (i j : Fin 3) :
    coshSq (localNeighbor t i) (localNeighbor t j) = (neighborCode t i j : ℝ)/81 := by
  have norm : ∀ s : Fin 7, ∀ n : Fin 3, OneCap.Physical.ip4 (neighborColumn s n) (neighborColumn s n) = 9 := by decide +kernel
  rw [OneCap.Physical.score_homogeneous (neighbor_represents t i).2 (neighbor_represents t j).2
    (neighbor_represents t i).1 (neighbor_represents t j).1,norm,norm]
  simp only [neighborCode,Int.cast_pow]
  norm_num

theorem ordered_neighbor_metric (u : (system hp a).Lift q) (i j : Fin 3) :
    coshSq ((physicalFlag hp a u).neighbor i) ((physicalFlag hp a u).neighbor j) =
      (neighborCode (stateType u.val.1) i j : ℝ)/81 :=
  (u.val.2.property _ _).trans (local_code _ i j)

/-- The ordered-neighbor metric alone recovers the complete gauge type,
even when the two reached flags belong to different endpoint systems. -/
theorem type_of_marked_motion {p' : Problem} {e' : Nat} (ht : p'∈suppliedTables) (b : Accepted p' e')
    {q' : Fin p'.n} (u : (system hp a).Lift q) (v : (system ht b).Lift q') (g : Motion)
    (hn : ∀ i, g.toEquiv ((physicalFlag hp a u).neighbor i) = (physicalFlag ht b v).neighbor i) :
    stateType u.val.1 = stateType v.val.1 := by
  apply code_separates
  intro i j
  have eq := g.metric ((physicalFlag hp a u).neighbor i) ((physicalFlag hp a u).neighbor j)
  rw [hn,hn,ordered_neighbor_metric,ordered_neighbor_metric] at eq
  exact_mod_cast ((div_left_inj' (by norm_num : (81:ℝ) ≠ 0)).mp eq.symm)

#print axioms type_of_marked_motion
#print axioms physicalFlag
#print axioms physicalFlag_internal
end Census.UniversalSite
