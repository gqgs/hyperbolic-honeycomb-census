import FourCapNeighbors
import FourCapBasisTest
import FourCapBasisRigidity
import ResidueFanOrders

/-! The full ambient stabilizer at the origin is exactly the 24-element
passive mirror residue. This identifies a symmetry of the entire coarse
tiling by three actual edge images, with no orientation assumption. -/
namespace Census.FourCap
open Geometry Set FourCapPrimal PrimalOrbit SiteSolids

private theorem passive_words (w : List (Fin 3)) (a : Fin 30) :
    (frameWord (w.map passive)).val (neighbor a) = neighbor (word edgeStep w a) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change action (passive i) ((frameWord (w.map passive)).val (neighbor a)) =
      neighbor (edgeStep i (word edgeStep w a))
    rw [ih,passive_neighbor]

private theorem passive_member (w : List (Fin 3)) :
    (frameWord (w.map passive)).val ∈ system.atPoint origin := by
  induction w with
  | nil => exact (system.atPoint origin).one_mem
  | cons i w ih =>
    have onWall : gap (passive i) origin = 0 := by
      fin_cases i <;> simp (config := {decide := true})
        [passive,origin,gap,gapV,row,Projective.hom,Projective.four,Fin.sum_univ_four]
    exact (system.atPoint origin).mul_mem (ResidueFan.mirror_mem system.perm onWall) ih

theorem fullStabilizer_mem (g : Motion) (hg : maps g family family)
    (ho : g.toEquiv origin = origin) : g.toEquiv ∈ system.atPoint origin := by
  obtain ⟨σ,moves⟩ := neighborPermutation g hg ho
  have grams (i j) : BasisTest.dp (σ i) (σ j) = BasisTest.dp i j :=
    neighbor_gram g ho (moves i) (moves j)
  have orth : BasisTest.orth (σ 0) (σ 13) (σ 14) :=
    ⟨(grams 0 13).trans BasisTest.canonicalOrth.1,(grams 0 14).trans BasisTest.canonicalOrth.2.1,
      (grams 13 14).trans BasisTest.canonicalOrth.2.2⟩
  have mark : BasisTest.mark (σ 0) (σ 13) (σ 14) (σ 1) := ⟨grams 0 1,grams 13 1,grams 14 1⟩
  obtain ⟨n,ex,ey,ez⟩ := BasisTest.listed _ _ _ _ orth mark
  let h := frameWord ((BasisTest.words n).map passive)
  have member : h.val ∈ system.atPoint origin := passive_member _
  have fixes : (frame h).toEquiv origin = origin := ResidueFan.fixes system.fixes origin member
  have one (a : Fin 30) (eq : σ a = BasisTest.image n a) :
      g.toEquiv (neighbor a) = (frame h).toEquiv (neighbor a) :=
    (moves a).trans ((congrArg neighbor eq).trans (passive_words (BasisTest.words n) a).symm)
  have agree := basis_rigid g (frame h) ho fixes (one 0 ex) (one 13 ey) (one 14 ez)
  exact agree.symm ▸ member

def fullOrigin : Set (Equiv.Perm Point) :=
  {p | ∃ g : Motion, p = g.toEquiv ∧ maps g family family ∧ p origin = origin}

theorem fullOrigin_eq : fullOrigin = (system.atPoint origin : Set (Equiv.Perm Point)) := by
  ext p
  constructor
  · rintro ⟨g,rfl,hm,ho⟩
    exact fullStabilizer_mem g hm ho
  · intro hp
    let g : system.G := ⟨p,system.included origin hp⟩
    exact ⟨frame g,rfl,family_maps g,ResidueFan.fixes system.fixes origin hp⟩

theorem fullOrigin_order : Nat.card fullOrigin = 24 := by
  rw [fullOrigin_eq]
  have endCorner : cornerPoint 7 = origin := by
    apply flat_inj
    norm_num [flat,xyz,cornerPoint,cornerVec,cornerNum,origin,Projective.four]
    decide +kernel
  change Nat.card (residue origin) = 24
  rw [← endCorner,CornerTable.geometric_corner_orders]
  decide +kernel

/-- Since the generated group is already vertex-transitive, the full root
stabilizer result also identifies the entire ambient symmetry group. -/
theorem fullSymmetry_eq :
    {p : Equiv.Perm Point | ∃ g : Motion, p = g.toEquiv ∧ maps g family family} =
      (system.group : Set (Equiv.Perm Point)) := by
  ext p
  constructor
  · rintro ⟨g,rfl,hm⟩
    have ho : corner (setup5.kind 0) (actualCell 0) origin := (root_corner _ _).mpr rfl
    obtain ⟨k,hk⟩ := geometric_site (show site family (g.toEquiv origin) from
      ⟨g.toEquiv '' actualCell 0,(hm _).mp (actual_mem 0),_,corner_transport ho⟩)
    let m := g.then (frame k).inv
    have fixed : m.toEquiv origin = origin := k.val.symm_apply_eq.mpr hk.symm
    have mem := system.included origin (fullStabilizer_mem m (maps_then hm (maps_inv (family_maps k))) fixed)
    have same : k.val * m.toEquiv = g.toEquiv := Equiv.ext (fun x => k.val.apply_symm_apply (g.toEquiv x))
    exact same ▸ system.group.mul_mem k.property mem
  · intro hp
    exact ⟨frame ⟨p,hp⟩,rfl,family_maps _⟩

#print axioms fullSymmetry_eq
#print axioms fullStabilizer_mem
#print axioms fullOrigin_eq
#print axioms fullOrigin_order
end Census.FourCap
