import UniversalOwnerResidue

/-! Coarse owners through a site are the distinct rank-three labels of its marked vertex chart.
A sector table consists of 56 labelled groups of six chart rows. -/
namespace Census.UniversalSite
open Geometry Set RegisterGauge RegisterMarks EndpointRegister EndpointContinuation FlagDevelopment.Models SiteSolids
open Projective FlagStarArithmetic KleinFlagSimplex
variable {p : Problem} {e : Nat} (hp : p ∈ suppliedTables) (a : Accepted p e) {q : Fin p.n}

def tagKind (t : Fin 7) := OneCap.Physical.kind (representative t)

def bin (b : Fin 56) : Kind :=
  if b.val < 8 then .tetra else if b.val < 32 then .truncatedTetra else .truncatedOcta

structure OwnerLabels {k : Fin 4} {I : Type*} (E : Entry k I) where
  row : Fin 56 → Fin 6 → I
  group : Fin (E.evidence.n 3) → Fin 56
  sector : I → Fin 6
  decode : ∀ b s, group (E.evidence.id (row b s) 3) = b ∧ sector (row b s) = s ∧
    bin b = tagKind (E.tag (row b s)) ∧ E.evidence.id (row b s) 3 = E.evidence.id (row b 0) 3
  encode : ∀ i, row (group (E.evidence.id i 3)) (sector i) = i

theorem OwnerLabels.sectors {k : Fin 4} {I : Type*} {E : Entry k I} (L : OwnerLabels E) (b : Fin 56) :
    Nonempty ({i : I // E.evidence.id i 3 = E.evidence.id (L.row b 0) 3} ≃ Fin 6) := by
  refine ⟨{ toFun := fun i => L.sector i.val, invFun := fun s => ⟨L.row b s,(L.decode b s).2.2.2⟩,
            left_inv := ?_, right_inv := fun s => (L.decode b s).2.1 }⟩
  intro i
  apply Subtype.ext
  have label := congrArg L.group i.property
  rw [(L.decode b 0).1] at label
  simpa only [label] using L.encode i.val

private theorem specified_corner (u : (system hp a).Lift q) :
    corner (tagKind (stateType u.val.1)) (owner hp a u) ((ranked hp a).corner u 0) := by
  let t := representative (stateType u.val.1)
  obtain ⟨y,hy,go⟩ := seed_zero OneCap.Physical.physical (OneCap.Physical.owner t)
  refine ⟨placement hp a u,owner_copy hp a u,y,hy,?_⟩
  rw [root_corner]
  exact congrArg u.val.2.val go

theorem corner_flag {C : Cell} (hC : C∈family hp a q) {k : Kind} {x : Point}
    (cor : corner k C x) : ∃ v : (system hp a).Lift q,
      owner hp a v = C ∧ (ranked hp a).corner v 0 = x ∧ k = tagKind (stateType v.val.1) := by
  obtain ⟨u,rfl⟩ := hC
  obtain ⟨g,copy,y,hy,rfl⟩ := cor
  have inside : g.toEquiv y ∈ owner hp a u := copy ▸ ⟨y,seedSolid hy,rfl⟩
  obtain ⟨w,internal,mem⟩ := assemble_owner hp a u inside
  let v := finish u w
  have own : owner hp a v = owner hp a u := hold_word hp a u w internal
  have other : corner k (owner hp a v) (g.toEquiv y) := own.symm ▸ ⟨g,copy,y,hy,rfl⟩
  obtain ⟨kt,z,seed,hit⟩ := (intrinsicCorners (owner_copy hp a v) k (g.toEquiv y)).mp other
  obtain ⟨s,hs,eq⟩ := mem
  let t := representative (stateType v.val.1)
  have same : s=(motion OneCap.Physical.physical (OneCap.Physical.owner t)).toEquiv z :=
    v.val.2.val.injective (eq.trans hit.symm)
  have zero := OneCap.Coarse.only_site t hs (same.symm ▸ ⟨z,seed,rfl⟩)
  exact ⟨v,own,(root_corner hp a v).trans (zero ▸ eq),kt⟩

private theorem chart_point_iff {k : Fin 4} {I : Type*} (E : Entry k I) (i j : I) (r : Fin 4) :
    (E.flag i).point (E.good i) r = (E.flag j).point (E.good j) r ↔ E.evidence.id i r = E.evidence.id j r := by
  refine ⟨E.evidence.id_of_point_eq E.good r,?_⟩
  intro same
  have m := ((E.evidence.marks i j).on r same).1
  have eq (t : Fin 4) : hom ((E.flag i).point (E.good i) r).val t =
      hom ((E.flag j).point (E.good j) r).val t := by
    simp only [Data.point_hom]
    exact (div_eq_div_iff (by exact_mod_cast ((E.good i).future r).ne')
      (by exact_mod_cast ((E.good j).future r).ne')).mpr (by exact_mod_cast m t)
  exact flat_inj (Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2)))

private theorem chart_point {I : Type*} (u : (system hp a).Lift q) (B : Based hp a 0 u.val.1 I)
    (i : I) (r : Fin 4) :
    (ranked hp a).corner ((B.entry.template hp a B.root).liftRow B.mark u B.hit i) r =
      (u.val.2 * (B.entry.frame B.root)⁻¹).val ((B.entry.flag i).point (B.entry.good i) r) := by
  let g := u.val.2 * (B.entry.frame B.root)⁻¹
  have ht : stateType (B.mark.state i) = B.entry.tag i := B.mark.observed i
  change g.val ((B.entry.frame i).val ((proto (stateType (B.mark.state i))).point (validProto _) r)) = _
  rw [ht]
  exact congrArg g.val ((proto _).push_point (validProto _) (B.entry.valid i)
    (Data.product_positive (B.entry.valid i)) r).symm

/-- The count holds at any based site with the given finite vertex-sector certificate. -/
theorem inventory_at_chart (dev : Develops hp a q) (u : (system hp a).Lift q)
    {I : Type*} (B : Based hp a 0 u.val.1 I) (L : OwnerLabels B.entry) (k : Kind) :
    Nonempty ({c : Cell // c ∈ family hp a q ∧ corner k c ((ranked hp a).corner u 0)} ≃ Fin (inventory k)) := by
  classical
  let C := B.entry.template hp a B.root
  let V := C.liftRow B.mark u B.hit
  have site (i : I) : (ranked hp a).corner (V i) 0 = (ranked hp a).corner u 0 := by
    apply (residue_iff_corner hp a dev u (V i) 0).mp
    rw [← C.exactRange B.mark u B.hit]
    exact Set.mem_range_self i
  have kind (i : I) : tagKind (stateType (V i).val.1) = tagKind (B.entry.tag i) :=
    congrArg tagKind (B.mark.observed i)
  have same (i j : I) : owner hp a (V i) = owner hp a (V j) ↔ B.entry.evidence.id i 3 = B.entry.evidence.id j 3 := by
    rw [owner_iff_center hp a dev]
    change (ranked hp a).corner (C.liftRow B.mark u B.hit i) 3 =
        (ranked hp a).corner (C.liftRow B.mark u B.hit j) 3 ↔ _
    rw [chart_point hp a u B i 3, chart_point hp a u B j 3, Equiv.apply_eq_iff_eq]
    exact chart_point_iff B.entry i j 3
  let f (b : {t : Fin 56 // bin t=k}) :
      {c : Cell // c∈family hp a q ∧ corner k c ((ranked hp a).corner u 0)} :=
    ⟨owner hp a (V (L.row b.val 0)),⟨_,rfl⟩,by
      have ck := specified_corner hp a (V (L.row b.val 0))
      rw [kind,← (L.decode b.val 0).2.2.1,b.property,site] at ck
      exact ck⟩
  have bij : Function.Bijective f := by
    constructor
    · intro b c h
      have ids := (same _ _).mp (congrArg Subtype.val h)
      apply Subtype.ext
      exact (L.decode b.val 0).1.symm.trans ((congrArg L.group ids).trans (L.decode c.val 0).1)
    · intro A
      obtain ⟨v,own,hx,ki⟩ := corner_flag hp a A.property.1 A.property.2
      have sm := (residue_iff_corner hp a dev u v 0).mpr hx
      rw [← C.exactRange B.mark u B.hit] at sm
      obtain ⟨i,rfl⟩ := sm
      let b := L.group (B.entry.evidence.id i 3)
      let s := L.sector i
      have row : L.row b s = i := L.encode i
      have typ : bin b=k := by
        rw [(L.decode b s).2.2.1,row,←kind,ki]
      refine ⟨⟨b,typ⟩,Subtype.ext (?_ : owner hp a (V (L.row b 0)) = A.val)⟩
      apply Eq.trans _ own
      exact (same _ _).mpr ((L.decode b s).2.2.2.symm.trans (congrArg (fun j => B.entry.evidence.id j 3) row))
  have count : Fintype.card {b : Fin 56 // bin b = k} = inventory k := by
    cases k <;> decide +kernel
  exact ⟨(Equiv.ofBijective f bij).symm.trans (Fintype.equivFinOfCardEq count)⟩

#print axioms OwnerLabels.sectors
#print axioms inventory_at_chart
end Census.UniversalSite
