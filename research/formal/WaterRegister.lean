import WaterGluing
namespace Census.Waterman
open Geometry Set SiteSolids

def motifs : List (T Int) := [(54,54,63),(54,54,72),(54,63,54),(54,72,54),
  (63,54,54),(72,54,54),(72,72,72)]
def tag (a b c : T Int) := motifs.idxOf (dot a b,dot a c,dot b c)
def thirdRay (f : Fin 56) (a b : T Int) : T Int :=
  let t := addT (ray f 0) (addT (ray f 1) (ray f 2))
  (t.1-a.1-b.1,t.2.1-a.2.1-b.2.1,t.2.2-a.2.2-b.2.2)

def flagTest (f : Fin 56) := decide (∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
  let a := ray f i; let b := ray f j; let c := ray f k
  let u := sideDir f i; let g := setup4.fan.across f k; let t := tag a b c
  t < 7 ∧ slot p4_0.tags t = t ∧ slot p4_0.s₁ t = tag b a c ∧ slot p4_0.s₂ t = tag a c b ∧
  slot p4_0.s₃ t = tag a b (thirdRay g a b) ∧
  slot p4_0.orders t = (if dot a b = 54 then 6 else if dot a b = 63 then 4 else 3) ∧
  (∃ i' j' k' : Fin 3, ray g i'=a ∧ ray g j'=b ∧ ray g k'=thirdRay g a b ∧
    i'≠j' ∧ j'≠k' ∧ i'≠k') ∧ g ≠ f ∧
  dot u (waterRow f).normal = (waterRow f).height ∧ dot u (waterRow g).normal = (waterRow g).height)
theorem flagTables (f : Fin 56) : flagTest f = true := by fin_cases f <;> decide +kernel

def flagTags := (List.finRange 56).flatMap fun f => (List.finRange 3).flatMap fun i =>
  (List.finRange 3).flatMap fun j => ((List.finRange 3).filter fun k => i != j && j != k && i != k).map fun k =>
    tag (ray f i) (ray f j) (ray f k)
theorem flagCounts : flagTags.length = 336 ∧ ∀ t : Fin 7, flagTags.count t.val = 48 := by decide +kernel

theorem reflectOrbit (u : Dir) (w : List Dir) (f : Fin 56) :
    changeFrame u '' orbitCell w f = orbitCell (u::w) f := by
  unfold orbitCell; rw [Set.image_image]; rfl
theorem reflectionSymmetry (u : Dir) : maps (reflection u) family family := by
  intro A; constructor
  · rintro ⟨w,f,rfl⟩; exact ⟨u::w,f,reflectOrbit u w f⟩
  · rintro ⟨w,f,eq⟩
    refine ⟨u::w,f,?_⟩
    change changeFrame u '' A = orbitCell w f at eq
    rw [← reflectOrbit,← eq,Set.image_image]
    simp
theorem wordSymmetry (w : List Dir) : maps (word w).motion family family := by
  induction w with
  | nil => exact maps_id _
  | cons u w ih => exact maps_then ih (reflectionSymmetry u)
theorem wordLocated (w : List Dir) (s : Site) : (word w).motion.toEquiv (located s) = located ((word w).site s) := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    change changeFrame u ((word w).motion.toEquiv _) = located (step u _)
    rw [ih,locatedStep]
theorem latticeTransitive (s t : Site) : ∃ g : Motion, maps g family family ∧ g.toEquiv (located s) = located t := by
  obtain ⟨w,hw⟩ := wordReach s
  obtain ⟨v,hv⟩ := wordReach t
  have a := wordLocated w root; rw [hw] at a
  have b := wordLocated v root; rw [hv] at b
  refine ⟨(word w).motion.inv.then (word v).motion,maps_then (maps_inv (wordSymmetry w)) (wordSymmetry v),?_⟩
  change (word v).motion.toEquiv ((word w).motion.toEquiv.symm (located s)) = _
  rw [← a,Equiv.symm_apply_apply,b]

theorem swapDistance (u : Dir) : coshSq (located root) (located (step u root)) = 64 := by
  rw [distanceToSite]
  simp [cost,located,project,flat,xyz,step,root,flip,castH,castT,liftPoint,pair,dot]; norm_num

/-- The actual edge involution fixes the incident cell and the actual
intersection with the adjacent cell. This gives the identity rank-zero move
on any marking of this flag invariant under ambient congruence. -/
theorem physicalEndpoint (f : Fin 56) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    let g := setup4.fan.across f k
    let A := cell (motion physical) setup4.kind f
    let B := cell (motion physical) setup4.kind g
    ∃ u : Dir, u.val = sideDir f i ∧
      maps (reflection u) family family ∧ coshSq (located root) (located (step u root)) = 64 ∧
      changeFrame u (located root) = located (step u root) ∧
      changeFrame u (located (step u root)) = located root ∧
      changeFrame u '' A = A ∧ changeFrame u '' (A ∩ B) = A ∩ B := by
  dsimp only
  let u : Dir := ⟨sideDir f i,((of_decide_eq_true (subdivisionTest f)) i).1⟩
  have t := of_decide_eq_true (flagTables f) i j k ij jk ik
  obtain ⟨_,_,_,_,_,_,_,_,onA,onB⟩ := t
  have A := fixedCell f u onA
  have B := fixedCell _ u onB
  refine ⟨u,rfl,reflectionSymmetry u,swapDistance u,locatedStep u _,by rw [locatedStep,step_step],A,?_⟩
  have inj : Function.Injective (changeFrame u) := (reflection u).toEquiv.injective
  rw [Set.image_inter inj,A,B]
#print axioms flagTables
#print axioms flagCounts
#print axioms latticeTransitive
#print axioms physicalEndpoint
end Census.Waterman
