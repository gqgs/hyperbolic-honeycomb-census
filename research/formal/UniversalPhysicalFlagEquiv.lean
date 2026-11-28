import UniversalPhysicalFlags

/-! Every physical ordered-neighbor flag of the coarse family occurs in its
reached flag system. Distinct reached flags give distinct physical flags by
the kernel-certified cardinalities of the two fibers over each site. -/
namespace Census.UniversalSite
open Geometry Set RegisterGauge RegisterMarks EndpointRegister EndpointContinuation FlagDevelopment.Models
variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}

private noncomputable def neighborOrder {X : Family} (f : Geometry.Flag X) :
    Fin 3 ≃ Recovery.Neighbors f.kind f.cell f.x := (Recovery.describe ⟨f,rfl⟩).2.2

private theorem neighbor_range {X : Family} (f : Geometry.Flag X) (y : Point) :
    y ∈ range f.neighbor ↔ corner f.kind f.cell y ∧ coshSq f.x y = 64 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (neighborOrder f i).property
  · intro h
    obtain ⟨i,eq⟩ := (neighborOrder f).surjective ⟨y,h⟩
    exact ⟨i,congrArg Subtype.val eq⟩

private theorem same_orders {X : Family} (f g : Geometry.Flag X) (kind : f.kind = g.kind)
    (cell : f.cell = g.cell) (x : f.x=g.x) : ∃ s : Equiv.Perm (Fin 3), Recovery.reorder s f=g := by
  have same : range g.neighbor = range f.neighbor := by
    ext y
    rw [neighbor_range,neighbor_range,kind,cell,x]
  let ef := Equiv.ofInjective f.neighbor f.separate
  let eg := Equiv.ofInjective g.neighbor g.separate
  let s := (eg.trans (Equiv.setCongr same)).trans ef.symm
  have neighbors : (Recovery.reorder s f).neighbor=g.neighbor := by
    funext i
    exact congrArg Subtype.val (ef.apply_symm_apply ((Equiv.setCongr same) (eg i)))
  refine ⟨s,?_⟩
  have ext {b c : Geometry.Flag X} (hk : b.kind=c.kind) (hc : b.cell=c.cell) (hx : b.x=c.x)
      (hn : b.neighbor=c.neighbor) : b=c := by cases b; cases c; congr
  exact ext kind cell x neighbors

private def changeWord : Fin 6 → List (Fin 4)
  | 0 => []
  | 1 => [1]
  | 2 => [2]
  | 3 => [1,2]
  | 4 => [2,1]
  | 5 => [1,2,1]

private def wordOrder : List (Fin 4) → Equiv.Perm (Fin 3)
  | [] => Equiv.refl _
  | r::w => (wordOrder w).trans (reordering r)

private theorem order_by_word (u : (system hp a).Lift q) (w : List (Fin 4))
    (ok : ∀ r∈w, r=1 ∨ r=2) :
    physicalFlag hp a (finish u w) = Recovery.reorder (wordOrder w) (physicalFlag hp a u) := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih =>
    change physicalFlag hp a (finish ((system hp a).rank q r u) w) = _
    rw [ih _ (fun t ht => ok t (List.mem_cons_of_mem r ht)),physicalFlag_internal hp a u r (ok r List.mem_cons_self)]
    exact Recovery.reorder_comp _ _ _

theorem physicalFlag_surjective : Function.Surjective (physicalFlag hp a (q:=q)) := by
  intro f
  have cor : corner f.kind f.cell f.x := by
    obtain ⟨g,h,x,_⟩ := f.cornerFrame
    exact ⟨g,h,x⟩
  obtain ⟨u,cell,root,kind⟩ := corner_flag hp a f.memberX cor
  obtain ⟨s,ord⟩ := same_orders (physicalFlag hp a u) f kind.symm cell ((physicalFlag_site hp a u).trans root)
  have reps : ∀ s : Equiv.Perm (Fin 3), ∃ i : Fin 6, wordOrder (changeWord i)=s := by decide +kernel
  obtain ⟨i,hi⟩ := reps s
  have ok : ∀ i : Fin 6, ∀ r : Fin 4, r ∈ changeWord i → r=1 ∨ r=2 := by decide +kernel
  exact ⟨finish u (changeWord i),(order_by_word hp a u _ (fun r hr => ok i r hr)).trans (hi ▸ ord)⟩

private theorem same_rows : ∀ t : Fin 17, (library t).omitted=0 → (library t).last+1 = 336 := by decide +kernel

private abbrev AtPoint (x : Point) := {u : (system hp a).Lift q // (ranked hp a).corner u 0=x}

private noncomputable def reached_at_site (hc : p∈Static.constructiveTables) (d : Develops hp a q)
    (u : (system hp a).Lift q) : AtPoint hp a (q:=q) ((ranked hp a).corner u 0) ≃ Fin 336 := by
  let loc := (Static.vertex_and_edge hc a u.val.1).some.1
  let B := atLocated hp loc (RegisterPhysical.physical loc.t)
  let C := B.entry.template hp a B.root
  have eq : restricted u {r | r ≠ 0} = {v | (ranked hp a).corner v 0 = (ranked hp a).corner u 0} :=
    Set.ext (fun v => residue_iff_corner hp a d u v 0)
  exact (Equiv.setCongr eq).symm.trans ((C.equivalence B.mark u B.hit).symm.trans
    (finCongr (same_rows loc.t loc.omitted)))

/-- The inverse uses ordinary finite cardinality at an arbitrary site and
keeps the original reached labels, including endpoint-state folds. -/
noncomputable def physicalFlagEquiv (hc : p∈Static.constructiveTables) (d : Develops hp a q) :
    (system hp a).Lift q ≃ Geometry.Flag (family hp a q) := by
  let X : Tiling := ⟨family hp a q,(eligible_iff_inventory hp a d).mpr (inventory_of_chart_library hp a hc d)⟩
  apply Equiv.ofBijective (physicalFlag hp a)
  refine ⟨?_,physicalFlag_surjective hp a⟩
  intro u v h
  let x := (ranked hp a).corner u 0
  have siteX : site X.val x := (site_iff hp a x).mpr ⟨u,rfl⟩
  have hv : (ranked hp a).corner v 0 = x := (physicalFlag_site hp a v).symm.trans
    ((congrArg Geometry.Flag.x h).symm.trans (physicalFlag_site hp a u))
  let f (w : AtPoint hp a (q:=q) x) : Recovery.AtSite X.val x :=
    ⟨physicalFlag hp a w.val,(physicalFlag_site hp a w.val).trans w.property⟩
  have sur : Function.Surjective f := by
    rintro ⟨g,hg⟩
    obtain ⟨w,eq⟩ := physicalFlag_surjective hp a g
    refine ⟨⟨w,(physicalFlag_site hp a w).symm.trans ((congrArg Geometry.Flag.x eq).trans hg)⟩,Subtype.ext eq⟩
  let eqv := (reached_at_site hp a hc d u).trans (Recovery.flagNumbering X x siteX).symm
  letI : Finite (AtPoint hp a (q:=q) x) := Finite.of_equiv _ (reached_at_site hp a hc d u).symm
  have inj := (Finite.injective_iff_surjective_of_equiv eqv).mpr sur
  exact congrArg Subtype.val (inj (show f ⟨u,rfl⟩ = f ⟨v,hv⟩ from Subtype.ext h))

@[simp] theorem physicalFlagEquiv_apply (hc : p∈Static.constructiveTables) (d : Develops hp a q)
    (u : (system hp a).Lift q) : physicalFlagEquiv hp a hc d u = physicalFlag hp a u := rfl

#print axioms physicalFlag_surjective
#print axioms physicalFlagEquiv
end Census.UniversalSite
