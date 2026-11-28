import FourCapPrimalEndData

namespace Census.FourCapPrimal
open Geometry Projective SiteSolids PrimalOrbit Set
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

def linkRay (a : Fin 30) := Links.vs5[a.val]!
def active (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩
def edgeKey (a : Fin 30) : Z4 := let v := linkRay a; four (-v.1) (-v.2.1) (-v.2.2) 24
def edgeBase (i : Fin 3) := edgeBases[i.val]!
def edgeStep (i : Fin 3) (a : Fin 30) := (edgeImages[i.val]!)[a.val]!
def eUp (a : Fin 30) := edgeParents[a.val]!
def eVia (a : Fin 30) := edgeVia[a.val]!
def eDepth (a : Fin 30) := edgeDepths[a.val]!
def rayId (f : Fin 56) (s : Fin 3) : Fin 30 :=
  let t := Links.fs5[f.val]!
  Fin.ofNat _ (SiteFan.triple t.i t.j t.k s)

theorem rayExact : ∀ f s, setup5.fan.ray f s = linkRay (rayId f s) := by decide +kernel
theorem rayNorm : ∀ a, Links.dot (linkRay a) (linkRay a) = 81 := by decide +kernel

private theorem rnorm (a : Fin 30) :
    ((linkRay a).1 : ℝ)*(linkRay a).1 + ((linkRay a).2.1 : ℝ)*(linkRay a).2.1 +
      ((linkRay a).2.2 : ℝ)*(linkRay a).2.2 = 81 := by exact_mod_cast rayNorm a

noncomputable def edgeV (a : Fin 30) : V :=
  ⟨-((linkRay a).1 : ℝ)/24,-((linkRay a).2.1 : ℝ)/24,-((linkRay a).2.2 : ℝ)/24⟩
theorem edgeDot (a : Fin 30) : (edgeV a).dot (edgeV a) = 81/576 := by
  unfold V.dot edgeV
  dsimp only
  linarith only [rnorm a]
noncomputable def neighbor (a : Fin 30) : Point := ⟨edgeV a,by rw [edgeDot]; norm_num⟩
theorem neighbor_metric (a : Fin 30) : coshSq origin (neighbor a) = 64 := by
  change (1-7 * origin.val.dot (edgeV a))^2 /
    ((1-7*origin.val.dot origin.val)*(1-7*(edgeV a).dot (edgeV a))) = 64
  rw [edgeDot]
  norm_num [origin,V.dot]
theorem neighborRep (a : Fin 30) : Represents (neighbor a) (edgeKey a) := by
  apply represents_flat.mpr
  exact ⟨by change (0:Int) < 24; decide,by simp [flat,xyz,neighbor,edgeV,keyPoint,edgeKey,four]⟩

theorem seedNeighbor (f : Fin 56) (s : Fin 3) : neighbor (rayId f s) ∈ seedSet f := by
  obtain ⟨p,hp,hval⟩ := seed_ray physical f s
  refine ⟨p,hp,?_⟩
  have rep : Represents p (invertKey (edgeKey (rayId f s))) := by
    apply represents_flat.mpr
    refine ⟨by change (0:Int) < 24; decide,?_⟩
    rw [hval]
    simp [SiteFan.Data.v,rayExact,SiteFan.castV,edgeKey,keyPoint,invertKey,four,div_eq_inv_mul]
  have eq := invert_rep rep
  rw [invertKey_twice] at eq
  exact represents_unique eq (neighborRep _)

theorem origin_rep : Represents origin (four 0 0 0 1) :=
  represents_flat.mpr ⟨by decide,by norm_num [flat,xyz,origin,keyPoint,four]⟩
theorem mirror_base (i : Fin 3) : action (active i) origin = neighbor (edgeBase i) := by
  have cert : ∀ k : Fin 3, samePlace (imv (integerMirror (active k)) (four 0 0 0 1))
      (edgeKey (edgeBase k)) := by decide +kernel
  exact represents_unique (move_rep _ origin_rep (cert i)) (neighborRep _)
theorem passive_neighbor (i : Fin 3) (a : Fin 30) : action (passive i) (neighbor a) = neighbor (edgeStep i a) := by
  have cert : ∀ (k : Fin 3) (s : Fin 30), samePlace (imv (integerMirror (passive k)) (edgeKey s))
      (edgeKey (edgeStep k s)) := by decide +kernel
  exact represents_unique (move_rep _ (neighborRep _) (cert i a)) (neighborRep _)

theorem passive_root (i : Fin 3) : action (passive i) origin = origin := by
  apply FourCap.wallFix
  fin_cases i <;> simp (config := {decide := true}) [passive,origin,FourCap.gap,FourCap.gapV,FourCap.row,hom,four,Fin.sum_univ_four]

theorem allNeighbors (a : Fin 30) : ∃ (w : List (Fin 3)) (j : Fin 3),
    word action (w.map passive) origin = origin ∧
    word action (w.map passive) (action (active j) origin) = neighbor a := by
  have tree : ∀ b : Fin 30, (∃ i : Fin 3, b = edgeBase i) ∨
      (edgeStep (eVia b) (eUp b) = b ∧ eDepth (eUp b) < eDepth b) := by decide +kernel
  induction a using (measure eDepth).wf.induction with
  | h a ih =>
    rcases tree a with ⟨i,rfl⟩ | ⟨back,lt⟩
    · exact ⟨[],i,rfl,mirror_base i⟩
    · obtain ⟨w,i,ho,hs⟩ := ih _ lt
      refine ⟨eVia a :: w,i,?_,?_⟩
      · simp only [List.map_cons,word,ho,passive_root]
      · simp only [List.map_cons,word,hs,passive_neighbor,back]

#print axioms allNeighbors
#print axioms seedNeighbor
end Census.FourCapPrimal
