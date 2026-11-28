import GeometricVertexFanReturn

/-! The one return gallery visits every physical cell at the link vertex,
once. Two disjoint gallery cycles would contain at least ten sectors. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Function Set
variable {X : Tiling} {o y : Point}

private theorem counts (w : List (Fin 5)) :
    w.count 0+w.count 1+w.count 2+w.count 3+w.count 4=w.length := by
  induction w with
  | nil => rfl
  | cons a t h => fin_cases a <;> simp [Fin.ext_iff] <;> omega

theorem period_lower (ho : site X.val o) (r : Mark (X:=X) (o:=o) (y:=y)) :
    5≤minimalPeriod (orientedPerm ho) r := by
  let n := minimalPeriod (orientedPerm ho) r
  let w := word ho r n r
  have h := (physical_five ho r).2.2.2
  change Wedge.pattern (w.count 0) (w.count 1) (w.count 2) (w.count 3) (w.count 4)=true at h
  simp [Wedge.pattern] at h
  have k := counts w
  have len : w.length=n := word_length ho r r n
  change 5≤n
  rcases h with h|h|h|h|h <;> omega

theorem orbit_complete (ho : site X.val o) (r v : Mark (X:=X) (o:=o) (y:=y)) :
    ∃ i : Fin (minimalPeriod (orientedPerm ho) r), (orientedPerm ho)^[i.val] r=v := by
  classical
  let p := orientedPerm (y:=y) ho
  have first (u : OrientedAt X o y) : Function.Injective (fun i : Fin 5 => p^[i.val] u) := by
    intro i j h
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod (i.isLt.trans_le (period_lower ho u)) (j.isLt.trans_le (period_lower ho u))).mp h)
  have meet : ∃ i j : Fin 5, p^[i.val] r=p^[j.val] v := by
    by_contra! separate
    let f : Fin 5 ⊕ Fin 5 → OrientedAt X o y := Sum.elim (fun i => p^[i.val] r) (fun j => p^[j.val] v)
    have inj : Injective f := by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (first r h)
      · exact (separate i j h).elim
      · exact (separate j i h.symm).elim
      · exact congrArg Sum.inr (first v h)
    letI := Fintype.ofEquiv (Fin 336) (flagNumbering X o ho).symm
    have bad := Nat.card_le_card_of_injective f inj
    have size : Nat.card (Fin 5 ⊕ Fin 5)=10 := by rw [Nat.card_eq_fintype_card]; decide
    rw [size] at bad
    exact (by omega : ¬10≤9) (bad.trans (degree_le_nine r))
  obtain ⟨i,j,m⟩ := meet
  let k := minimalPeriod p v-j.val
  have endeq : k+j.val=minimalPeriod p v := Nat.sub_add_cancel (j.isLt.le.trans (period_lower ho v))
  have h : p^[k+i.val] r=v := by
    rw [Function.iterate_add_apply,m,←Function.iterate_add_apply,endeq]
    exact isPeriodicPt_minimalPeriod p v
  refine ⟨⟨(k+i.val) % minimalPeriod p r,Nat.mod_lt _ ((by decide : 0<5).trans_le (period_lower ho r))⟩,?_⟩
  exact iterate_mod_minimalPeriod_eq.trans h

theorem orbit_bijection (ho : site X.val o) (r : Mark (X:=X) (o:=o) (y:=y)) :
    Bijective (fun i : Fin (minimalPeriod (orientedPerm ho) r) => (orientedPerm ho)^[i.val] r) :=
  ⟨fun i j h => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp h),orbit_complete ho r⟩

private theorem mark_at (u : AtSite X.val o) :
    ∃ v : OrientedAt X o (u.val.neighbor 0), node v.val=node u := by
  by_cases pos : 0<signed u.val
  · exact ⟨⟨u,rfl,pos⟩,rfl⟩
  · let g : AtSite X.val o := ⟨swapSides u.val,u.property⟩
    have eq : g.val.neighbor 0=u.val.neighbor 0 := by
      change u.val.neighbor ((Equiv.swap (1:Fin 3) 2) 0)=_
      norm_num [Equiv.swap_apply_def,Fin.ext_iff]
    exact ⟨⟨g,eq,by change 0<signed (swapSides _); rw [swap_sign]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt pos) (signed_ne _))⟩,rfl⟩

/-- Counting sectors counts genuine incident material cells, each once. -/
noncomputable def ownerEquiv (r : Mark (X:=X) (o:=o) (y:=y)) :
    OrientedAt X o y ≃ {s : Node X o // y∈s.2.val} := by
  let f (u : OrientedAt X o y) : {s : Node X o // y∈s.2.val} :=
    ⟨node u.val,Eq.mp (congrArg (fun z : Point => z∈u.val.val.cell) u.property.1) (corner_peak (Edge.edge_corner u.val.val 0)).1⟩
  apply Equiv.ofBijective f
  refine ⟨fun u v eq => shared_node u v (congrArg Subtype.val eq),?_⟩
  rintro ⟨s,sy⟩
  have ysite : site X.val y := ⟨r.val.val.cell,r.val.val.memberX,r.val.val.kind,Eq.mp (congrArg (corner r.val.val.kind r.val.val.cell) r.property.1) (Edge.edge_corner r.val.val 0)⟩
  obtain ⟨k,h⟩ := material_cell_at_site ysite s.2.property.1 sy
  obtain ⟨m,copy,_,_⟩ := s.2.property.2
  have kind := ((intrinsicCorners copy k y).mp h).1
  have shell : coshSq o y=64 := by simpa only [r.val.property,r.property.1] using r.val.val.edges 0
  let n : Neighbors s.1 s.2.val o := ⟨y,kind ▸ h,shell⟩
  let j := (names s).symm n
  let u := atNode s ((Equiv.swap 0 j).trans (names s))
  have same : u.val.neighbor 0=y := by
    change ((names s) ((Equiv.swap 0 j) 0)).val=y
    rw [Equiv.swap_apply_left]; exact congrArg Subtype.val ((names s).apply_symm_apply n)
  obtain ⟨v,cell⟩ := mark_at u
  let w : OrientedAt X o y := ⟨v.val,v.property.1.trans same,v.property.2⟩
  exact ⟨w,Subtype.ext (cell.trans (by cases s; rfl))⟩

/-- At every actual link vertex the gallery and the inventory hypotheses
refer to the same material objects. Its true width and Gaussian return
come from the finite successor sequence. -/
theorem every_vertex (s : Node X o) (i : Fin 3) :
    let y := ((names s) i).val
    ∃ (r : OrientedAt X o y) (ho : site X.val o),
      let n := minimalPeriod (orientedPerm ho) r
      let w := word ho r n r
      Bijective (fun j : Fin n => ownerEquiv r ((orientedPerm ho)^[j.val] r)) ∧
      0<n ∧ n≤9 ∧ Wedge.closed (Wedge.product w)=true ∧
      Wedge.pattern (w.count 0) (w.count 1) (w.count 2) (w.count 3) (w.count 4)=true := by
  let u := atNode s ((Equiv.swap 0 i).trans (names s))
  obtain ⟨v,_⟩ := mark_at u
  have ey : u.val.neighbor 0=((names s) i).val := by
    change ((names s) ((Equiv.swap 0 i) 0)).val=_
    rw [Equiv.swap_apply_left]
  let r : OrientedAt X o ((names s) i).val := ⟨v.val,v.property.1.trans ey,v.property.2⟩
  let ho : site X.val o := ⟨s.2.val,s.2.property.1,s.1,s.2.property.2⟩
  exact ⟨r,ho,(ownerEquiv r).bijective.comp (orbit_bijection ho r),physical_five ho r⟩

#print axioms orbit_complete
#print axioms ownerEquiv
#print axioms every_vertex
end Census.Geometry.Recovery.SiteSphere.VertexFan
