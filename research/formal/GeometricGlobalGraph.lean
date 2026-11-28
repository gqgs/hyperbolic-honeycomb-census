import GeometricGalleryConnectivity

/-! Global gallery connectivity of the physical flags follows from
connectivity within a cell, around a vertex, and of the locally finite
closed cover of the connected Klein ball. -/
namespace Census.Geometry.Recovery.Machine
open Set Filter Topology
variable {X : Tiling}

private theorem face_has_corner {A F : Cell} {k g} (copy : modelCopy A k g) (fac : face A F) :
    ∃ x∈F, corner k A x := by
  classical
  have back := MetricHalfspace.face_image g.inv fac
  change face (g.toEquiv.symm '' A) (g.toEquiv.symm '' F) at back
  rw [copy,g.toEquiv.symm_image_image] at back
  obtain ⟨⟨p,hp⟩,_,n,b,support,cut⟩ := back
  obtain ⟨v,hv,high⟩ := Set.exists_max_image {y : Point | seed k y} (fun y => n.dot y.val)
    (finiteModelSites k) (existsSeed k)
  rw [cut] at hp
  have mx := hp.1 n (n.dot v.val) high
  rw [hp.2] at mx
  have member : v ∈ g.toEquiv.symm '' F := cut ▸ ⟨seedSolid hv,le_antisymm (support v (seedSolid hv)) mx⟩
  obtain ⟨q,hq,eq⟩ := member
  exact ⟨q,hq,g,copy,v,hv,(congrArg g.toEquiv eq.symm).trans (g.toEquiv.apply_symm_apply _)⟩

abbrev GlobalPath (f h : Flag X.val) :=
  Relation.EqvGen (fun u v : Flag X.val => ∃ i : Fin 4, move i u=v) f h

private theorem cell_path {f h : Flag X.val} (eq : f.cell=h.cell) : GlobalPath f h := by
  have path := same_cell_connected eq
  clear eq
  induction path with
  | rel u v op =>
    obtain ⟨i,rfl⟩ := op
    apply Relation.EqvGen.rel
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h j => exact .trans _ _ _ h j

private theorem site_path {o : Point} (f h : AtSite X.val o) : GlobalPath f.val h.val := by
  have path := physical_flags_at_site_connected f h
  induction path with
  | rel u v op =>
    obtain ⟨i,rfl⟩ := op
    apply Relation.EqvGen.rel
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h j => exact .trans _ _ _ h j

private theorem touching {f h : Flag X.val} (touch : (f.cell ∩ h.cell).Nonempty) : GlobalPath f h := by
  by_cases same : f.cell=h.cell
  · exact cell_path same
  have faces := (X.property.faceToFace _ f.memberX _ h.memberX same).resolve_left touch.ne_empty
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨j,rep,_,_⟩ := h.cornerFrame
  obtain ⟨o,here,cf⟩ := face_has_corner copy faces.1
  have ch := across_corner cf rep faces.2 inter_subset_left here
  let A : Node X o := ⟨f.kind,f.cell,f.memberX,cf⟩
  let B : Node X o := ⟨h.kind,h.cell,h.memberX,ch⟩
  let fa := atNode A (three cf).some
  let fb := atNode B (three ch).some
  exact .trans _ _ _ (cell_path (show f.cell=fa.val.cell from rfl))
    (.trans _ _ _ (site_path fa fb) (cell_path (show fb.val.cell=h.cell from rfl)))

theorem flag_at_cell (X : Tiling) (A : X.val) : ∃ f : Flag X.val, f.cell=A.val := by
  obtain ⟨k,o,c⟩ := cellHasCorner X A.property
  let N : Node X o := ⟨k,A.val,A.property,c⟩
  exact ⟨(atNode N (three c).some).val,rfl⟩

theorem flags_connected (X : Tiling) (f h : Flag X.val) : GlobalPath f h := by
  classical
  let domain (c : Bool) : Set Point := {x | ∃ w : Flag X.val, x∈w.cell ∧ (decide (GlobalPath f w))=c}
  have covers (x : Point) : x∈domain true ∪ domain false := by
    obtain ⟨A,hA,mem⟩ := X.property.covers x
    obtain ⟨w,atA⟩ := flag_at_cell X ⟨A,hA⟩
    by_cases yes : GlobalPath f w
    · exact Or.inl ⟨w,atA ▸ mem,decide_eq_true yes⟩
    · exact Or.inr ⟨w,atA ▸ mem,decide_eq_false yes⟩
  have openDom (c : Bool) : IsOpen (domain c) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨w,inW,tag⟩
    obtain ⟨U,near,star⟩ := incident_neighborhood X x
    apply Filter.mem_of_superset near
    intro y hy
    obtain ⟨A,hA,mem⟩ := X.property.covers y
    obtain ⟨v,eq⟩ := flag_at_cell X ⟨A,hA⟩
    have vw := touching (X:=X) (f:=w) (h:=v) ⟨x,inW,eq ▸ star y hy _ hA mem⟩
    have same : GlobalPath f v ↔ GlobalPath f w :=
      ⟨fun z => .trans _ _ _ z (.symm _ _ vw),fun z => .trans _ _ _ z vw⟩
    exact ⟨v,eq ▸ mem,(by simpa only [same] using tag)⟩
  by_contra missing
  letI : ContractibleSpace Point := coordinateHomeomorph.contractibleSpace_iff.mpr
    (ballConvex.contractibleSpace ⟨(0,0,0),by norm_num [ball]⟩)
  have pre : IsPreconnected (Set.univ : Set Point) := isPreconnected_univ
  have yes : f.x∈domain true := ⟨f,(corner_peak (Edge.flag_corner f)).1,decide_eq_true (.refl _)⟩
  have no : h.x∈domain false := ⟨h,(corner_peak (Edge.flag_corner h)).1,decide_eq_false missing⟩
  obtain ⟨x,_,p,q⟩ := pre _ _ (openDom true) (openDom false) (fun t _ => covers t)
    ⟨f.x,trivial,yes⟩ ⟨h.x,trivial,no⟩
  obtain ⟨a,ha,pa⟩ := p
  obtain ⟨b,hb,pb⟩ := q
  exact (of_decide_eq_false pb) (.trans _ _ _ (of_decide_eq_true pa) (touching ⟨x,ha,hb⟩))

#print axioms flags_connected
end Census.Geometry.Recovery.Machine
