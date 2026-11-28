import UniversalSiteMoves
import UniversalCellMarking
import RegisterPhysicalProofs.T14
import RegisterPhysicalProofs.T15
import RegisterPhysicalProofs.T16
import OneCapCoarseSupport

/-! Every internal rank-three residue in any supplied accepted register
is exactly an actual copy of one of the three permitted solids. The
finite score cover at its center supplies the containing tangent cone;
the solid's supporting face supplies the fourth closed halfspace. -/
namespace Census.UniversalSite
open Geometry Set RegisterGauge RegisterMarks EndpointRegister EndpointContinuation FlagDevelopment.Models
open Projective SiteSolids
open OneCap.Physical (markedCell)
open FlagStarArithmetic KleinFlagSimplex

variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}

def owner (u : (system hp a).Lift q) : Cell :=
  u.val.2.val '' markedCell (representative (stateType u.val.1))

noncomputable def placement (u : (system hp a).Lift q) : Motion :=
  (motion OneCap.Physical.physical (OneCap.Physical.owner (representative (stateType u.val.1)))).then
    ((models hp a).motion u.val.2)

theorem owner_copy (u : (system hp a).Lift q) :
    modelCopy (owner hp a u) (OneCap.Physical.kind (representative (stateType u.val.1))) (placement hp a u) := by
  change u.val.2.val '' ((motion OneCap.Physical.physical _).toEquiv '' solid _) = _
  rw [image_image]
  rfl

theorem inside (u : (system hp a).Lift q) : (models hp a).body u ⊆ owner hp a u :=
  image_mono (OneCap.Physical.prototype_inside _)

theorem hold (u : (system hp a).Lift q) (r : Fin 4) (ne : r≠3) :
    owner hp a ((system hp a).rank q r u) = owner hp a u := by
  change (u.val.2*((system hp a).shift r u.val.1)).val '' markedCell _=u.val.2.val '' markedCell _
  rw [← matches_owner hp a u.val.1 r ne, image_image]
  rfl

theorem hold_word (u : (system hp a).Lift q) (w : List (Fin 4)) (nw : ∀ r∈w,r≠3) :
    owner hp a (finish u w)=owner hp a u := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih =>
    exact (ih ((system hp a).rank q r u) (fun t ht => nw t (List.mem_cons_of_mem _ ht))).trans (hold hp a u r (nw r List.mem_cons_self))

private noncomputable def geo : (t : Fin 17) → (library t).omitted=3 → GeometryOf (library t)
  | ⟨0,_⟩,h => False.elim ((by decide : (library 0).omitted ≠ 3) h)
  | ⟨1,_⟩,h => False.elim ((by decide : (library 1).omitted ≠ 3) h)
  | ⟨2,_⟩,h => False.elim ((by decide : (library 2).omitted ≠ 3) h)
  | ⟨3,_⟩,h => False.elim ((by decide : (library 3).omitted ≠ 3) h)
  | ⟨4,_⟩,h => False.elim ((by decide : (library 4).omitted ≠ 3) h)
  | ⟨5,_⟩,h => False.elim ((by decide : (library 5).omitted ≠ 3) h)
  | ⟨6,_⟩,h => False.elim ((by decide : (library 6).omitted ≠ 3) h)
  | ⟨7,_⟩,h => False.elim ((by decide : (library 7).omitted ≠ 3) h)
  | ⟨8,_⟩,h => False.elim ((by decide : (library 8).omitted ≠ 3) h)
  | ⟨9,_⟩,h => False.elim ((by decide : (library 9).omitted ≠ 3) h)
  | ⟨10,_⟩,h => False.elim ((by decide : (library 10).omitted ≠ 3) h)
  | ⟨11,_⟩,h => False.elim ((by decide : (library 11).omitted ≠ 3) h)
  | ⟨12,_⟩,h => False.elim ((by decide : (library 12).omitted ≠ 3) h)
  | ⟨13,_⟩,h => False.elim ((by decide : (library 13).omitted ≠ 3) h)
  | ⟨14,_⟩,_ => RegisterPhysical.physical14
  | ⟨15,_⟩,_ => RegisterPhysical.physical15
  | ⟨16,_⟩,_ => RegisterPhysical.physical16
  | ⟨n+17,h⟩,_ => False.elim (by omega)

private theorem assemble {I : Type*} [Finite I] (u : (system hp a).Lift q) (B : Based hp a 3 u.val.1 I)
    {x : Point} (hx : x∈owner hp a u) :
    ∃ w, (∀ r∈w, r≠3) ∧ x ∈ (models hp a).body (finish u w) := by
  let E := B.entry
  let C := E.template hp a B.root
  let g := u.val.2 * (E.frame B.root)⁻¹
  let z := g.val.symm x
  have inv : g.val z=x := g.val.apply_symm_apply x
  letI : Nonempty I := ⟨B.root⟩
  obtain ⟨j,cone⟩ := (E.evidence.cover E.good).covers z
  let v := C.liftRow B.mark u B.hit j
  have localmem : v∈restricted u {r | r≠3} := by
    rw [← C.exactRange B.mark u B.hit]
    exact Set.mem_range_self j
  obtain ⟨w,okw,endw⟩ := localmem
  have same : owner hp a v = owner hp a u := endw ▸ hold_word hp a u w okw
  have ht : stateType (B.mark.state j) = E.tag j := B.mark.observed j
  have im : owner hp a v=g.val '' ((E.frame j).val '' markedCell (representative (E.tag j))) := by
    change (g*E.frame j).val '' markedCell (representative (stateType (B.mark.state j))) = _
    rw [ht,image_image]; rfl
  have lifted : g.val z∈g.val '' ((E.frame j).val '' markedCell (representative (E.tag j))) := by
    rw [inv,← im,same]; exact hx
  obtain ⟨y,hy,eq⟩ := g.val.injective.mem_set_image.mp lifted
  have wall : 0≤(E.flag j).side 3 z := by
    rw [← eq]
    apply (OneCap.Coarse.push_side_nonneg (proto (E.tag j)) (E.valid j) 3 _).mpr
    change 0≤(proto (E.tag j)).side 3 (((E.frame j).val.symm) ((E.frame j).val y))
    rw [Equiv.symm_apply_apply]
    exact OneCap.Coarse.clip_owner _ hy
  refine ⟨w,okw,?_⟩
  rw [endw,(E.footprint B.mark u B.hit j).1]
  exact ⟨z,bodyOfTangent _ _ cone wall,inv⟩

theorem assemble_owner (u : (system hp a).Lift q) {x : Point} (hx : x∈owner hp a u) :
    ∃ w, (∀ r∈w,r≠3) ∧ x ∈ (models hp a).body (finish u w) := by
  let loc := UniversalCell.marking hp a u.val.1
  exact assemble hp a u (atLocated hp loc (geo loc.t loc.omitted)) hx

theorem owner_eq_union (u : (system hp a).Lift q) :
    owner hp a u = ⋃ v : ↥(restricted u {r | r≠3}), (models hp a).body v.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨w,ok,here⟩ := assemble_owner hp a u hx
    exact mem_iUnion.mpr ⟨⟨finish u w,w,ok,rfl⟩,here⟩
  · intro h
    obtain ⟨⟨v,w,ok,rfl⟩,here⟩ := mem_iUnion.mp h
    exact hold_word hp a u w ok ▸ inside hp a _ here

#print axioms owner_copy
#print axioms owner_eq_union
end Census.UniversalSite
