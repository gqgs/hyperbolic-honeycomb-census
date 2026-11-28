import RootOrbits
import FourCapPrimalSignature
import FourCapNeighbors
import FourCapPrimalEndpoint

/-! Classification of physical flag orbits for the realized alternating-four-cap family.
All isometries preserving the family are admitted, with either determinant sign. -/
namespace Census.FourCap
open Geometry Projective PrimalOrbit FourCapPrimal SiteSolids Set
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

private theorem separateCert : ∀ (a : RootFlag) (i j : Fin 3),
    rayOf a i = rayOf a j → i=j := by
  have fr : ∀ f : Fin 56, Function.Injective (rayId f) := by decide +kernel
  have sp : ∀ b : Fin 6, Function.Injective (fun k : Fin 3 => (slotPerms[b.val]!)[k.val]!) := by decide +kernel
  exact fun a i j h => sp ⟨a.val%6,Nat.mod_lt _ (by decide)⟩ (fr _ h)

noncomputable def rootFlag (a : RootFlag) : Geometry.Flag family where
  kind := setup5.kind (faceOf a)
  cell := actualCell (faceOf a)
  x := origin
  neighbor j := neighbor (rayOf a j)
  memberX := actual_mem _
  separate := fun i j h => separateCert a i j (neighbor_injective h)
  cornerFrame := by
    let f := faceOf a
    have base := (intrinsicCorners (actualModel f) (setup5.kind f) origin).mp ((root_corner _ f).mpr rfl)
    refine ⟨_,actualModel f,base.2,?_⟩
    intro j
    change neighbor (rayOf a j) ∈ ((motion physical f).then antipode).toEquiv '' {y | seed (setup5.kind f) y}
    rw [← actualSeeds]
    exact seedNeighbor f (slotOf a j)
  edges j := neighbor_metric _

private theorem equalsFlag {a b : Geometry.Flag family} (k : a.kind=b.kind) (c : a.cell=b.cell)
    (o : a.x=b.x) (n : ∀ i, a.neighbor i=b.neighbor i) : a=b := by
  cases a; cases b; congr; exact funext n

theorem flagsAtRoot (b : Geometry.Flag family) (atRoot : b.x=origin) : ∃ a : RootFlag, rootFlag a=b := by
  obtain ⟨g,copy,base,nearby⟩ := b.cornerFrame
  have co : corner b.kind b.cell origin := atRoot ▸ ⟨g,copy,base⟩
  obtain ⟨y,hy,ey⟩ := base
  have inside : origin ∈ b.cell := atRoot ▸ (copy ▸ ⟨y,seedSolid hy,ey⟩ : b.x ∈ b.cell)
  obtain ⟨f,eq⟩ := root_cells b.cell b.memberX inside
  rw [eq] at co
  have kind := (root_corner _ _).mp co
  have each (j) : ∃ i, b.neighbor j = neighbor (rayId f i) := by
    have cor : corner b.kind b.cell (b.neighbor j) := ⟨g,copy,nearby j⟩
    rw [eq] at cor
    have h := ((intrinsicCorners (actualModel f) _ _).mp cor).2
    rw [← actualSeeds] at h
    exact edge_in_cell h (atRoot ▸ b.edges j)
  choose v hv using each
  have inj : Function.Injective v := fun i j h => b.separate (by rw [hv i,hv j,h])
  obtain ⟨a,ha,i,j,k⟩ := orderedSlots f (v 0) (v 1) (v 2)
    (fun h => (by decide : (0:Fin 3)≠1) (inj h))
    (fun h => (by decide : (0:Fin 3)≠2) (inj h))
    (fun h => (by decide : (1:Fin 3)≠2) (inj h))
  refine ⟨a,equalsFlag ((congrArg setup5.kind ha).trans kind) ((congrArg actualCell ha).trans eq.symm)
    atRoot.symm ?_⟩
  intro t; change neighbor (rayOf a t) = b.neighbor t
  unfold rayOf; rw [ha,hv t]
  apply congrArg (fun u => neighbor (rayId f u))
  fin_cases t
  · exact i
  · exact j
  · exact k

theorem ambientMarks (a b : RootFlag) :
    (flagOrbits family).r (rootFlag a) (rootFlag b) ↔ mark a=mark b := by
  constructor
  · rintro ⟨g,pres,_,_,fixes,n⟩
    obtain ⟨s,images⟩ := neighborPermutation g pres fixes
    apply mark_of_motion g s images
    intro j
    exact neighbor_injective ((images _).symm.trans (n j))
  · intro h
    obtain ⟨w,rfl⟩ := (label_iff _ _).mp h
    clear h
    induction w with
    | nil => exact (flagOrbits family).refl _
    | cons i w ih =>
      apply (flagOrbits family).trans ih
      let f := word flagStep w a
      obtain ⟨edges,cellMap⟩ := geometricMove i f
      let g := frame (generator (passive i))
      have topo : corner (setup5.kind (faceOf f)) (actualCell (faceOf (flagStep i f))) origin := by
        have o := corner_transport (g := g) ((root_corner _ (faceOf f)).mpr rfl)
        change corner _ (action (passive i) '' actualCell _) (action (passive i) origin) at o
        rwa [cellMap,passive_root] at o
      exact ⟨g,family_maps _,((root_corner _ _).mp topo).symm,cellMap,passive_root i,edges⟩

theorem representativeMarks (t : Fin 14) : mark (leader t)=t := by decide +revert +kernel

/-- Exact index of the entire geometric flag quotient for this concrete tiling.
The index uses the numbering of the independently enumerated endpoint p5_0. -/
noncomputable def geometricFlagIndex : Quotient (flagOrbits family) ≃ Fin 14 := by
  let enc (t : Fin 14) := Quotient.mk (flagOrbits family) (rootFlag (leader t))
  apply (Equiv.ofBijective enc ?_).symm
  constructor
  · intro i j e
    have h := (ambientMarks _ _).mp (@Quotient.exact _ (flagOrbits family) _ _ e)
    exact (representativeMarks i).symm.trans (h.trans (representativeMarks j))
  · intro q
    induction q using Quotient.inductionOn with
    | _ b =>
      have os : site family origin := (site_iff _).mpr originSite
      obtain ⟨g,pres,atRoot⟩ := fourCapEligible.vertexTransitive b.x b.isSite origin os
      obtain ⟨a,ha⟩ := flagsAtRoot (b.transport g pres) atRoot
      refine ⟨mark a,Quotient.sound ((flagOrbits family).trans ((ambientMarks _ _).mpr (representativeMarks _)) ?_)⟩
      rw [ha]; exact (flagOrbits family).symm ⟨g,pres,rfl,rfl,rfl,fun _ => rfl⟩

theorem physicalState (a : RootFlag) :
    geometricFlagIndex (Quotient.mk (flagOrbits family) (rootFlag a)) = mark a := by
  have e : geometricFlagIndex.symm (mark a) = Quotient.mk (flagOrbits family) (rootFlag a) :=
    Quotient.sound ((ambientMarks _ _).mpr (representativeMarks _))
  rw [← e,Equiv.apply_symm_apply]

/-- The concrete rank-zero edge swap fixes the two incident solids and their
common face, and the transported flag has its original p5_0 state. -/
theorem flagEndpoint (a : RootFlag) : ∃ (g : system.G) (pres : maps (frame g) family family),
    g.val origin = neighbor (rayOf a 0) ∧ g.val (neighbor (rayOf a 0)) = origin ∧
    g.val '' actualCell (faceOf a) = actualCell (faceOf a) ∧
    g.val '' (actualCell (faceOf a) ∩ actualCell (faceOf (rankThree a))) =
      actualCell (faceOf a) ∩ actualCell (faceOf (rankThree a)) ∧
    geometricFlagIndex (Quotient.mk (flagOrbits family) ((rootFlag a).transport (frame g) pres)) = mark a := by
  obtain ⟨g,pres,go,gn,fix⟩ := physicalEdgeReflection (rayOf a 0)
  have rootIn (f : Fin 56) := ((star_at_origin _).mpr ⟨f,rfl⟩).2
  have nearIn (z : RootFlag) : neighbor (rayOf z 0) ∈ actualCell (faceOf z) := by
    rw [actual_hull]
    exact fun l hl => hl _ (seedNeighbor _ _)
  have first : rayOf (rankThree a) 0 = rayOf a 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,_⟩ := of_decide_eq_true (rankCert a)
    exact h
  have fa := fix _ (actual_mem (faceOf a)) (rootIn _) (nearIn a)
  have fb := fix _ (actual_mem (faceOf (rankThree a))) (rootIn _) (first ▸ nearIn (rankThree a))
  refine ⟨g,pres,go,gn,fa,?_,?_⟩
  · rw [Set.image_inter g.val.injective,fa,fb]
  · have e : Quotient.mk (flagOrbits family) (rootFlag a) =
        Quotient.mk (flagOrbits family) ((rootFlag a).transport (frame g) pres) :=
      Quotient.sound ⟨frame g,pres,rfl,rfl,rfl,fun _ => rfl⟩
    rw [← e,physicalState]

#print axioms flagEndpoint
#print axioms flagsAtRoot
#print axioms ambientMarks
#print axioms geometricFlagIndex
#print axioms physicalState
end Census.FourCap
