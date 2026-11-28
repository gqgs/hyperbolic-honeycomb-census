import GeometricSiteTangent

/-! Spherical sections of the actual incident radial cones at a site. -/
namespace Census.Geometry.Recovery.SiteSphere
open Set Machine Topology Filter
variable {X : Tiling} {o : Point}

def patch (a : Node X o) : Set (Sphere o) :=
  {v | ∃ t : ℝ, 0<t ∧ flat o + t • v.val ∈ flat '' a.2.val}

private theorem positive_near {S : Set ℝ} (h : S∈𝓝 (0:ℝ)) : ∃ t∈S, 0<t := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r/2,sub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith),by linarith⟩

theorem patch_covers (ho : site X.val o) (v : Sphere o) : ∃ a : Node X o, v∈patch a := by
  obtain ⟨S,sh,loc⟩ := incident_neighborhood X o
  have op : IsOpenMap flat := ballOpen.isOpenMap_subtype_val.comp coordinateHomeomorph.isOpenMap
  have nh := (op _ isOpen_interior).mem_nhds (mem_image_of_mem flat (mem_interior_iff_mem_nhds.mpr sh))
  have ct : Continuous (fun t : ℝ => flat o+t • v.val) := by fun_prop
  have pulled : (fun t : ℝ => flat o+t • v.val) ⁻¹' (flat '' interior S) ∈ 𝓝 (0:ℝ) :=
    ct.continuousAt (by simpa using nh)
  obtain ⟨t,⟨p,hp,hz⟩,ht⟩ := positive_near pulled
  obtain ⟨A,hA,pa⟩ := X.property.covers p
  obtain ⟨k,co⟩ := material_cell_at_site ho hA (loc p (interior_subset hp) A hA pa)
  exact ⟨⟨k,A,hA,co⟩,t,ht,p,pa,hz⟩

theorem at_smaller (a : Node X o) {v : Triple} {s t : ℝ} (hs : 0<s) (hst : s≤t)
    (h : flat o+t • v ∈ flat '' a.2.val) : flat o+s • v ∈ flat '' a.2.val := by
  have ht := hs.trans_le hst
  have le : s/t ≤ 1 := (div_le_one ht).mpr hst
  have ho := mem_image_of_mem flat (corner_peak a.2.property.2).1
  have c := cell_convex X a.2.property.1 ho h (sub_nonneg.mpr le) (div_nonneg hs.le ht.le)
    (show (1-s/t)+s/t=1 by ring)
  have e : (1-s/t) • flat o + (s/t) • (flat o+t • v)=flat o+s • v := by
    rw [smul_add,smul_smul,div_mul_cancel₀ s ht.ne',←add_assoc,←add_smul,sub_add_cancel,one_smul]
  exact e ▸ c

private theorem cells_ne {a b : Node X o} (hne : a≠b) : a.2.val≠b.2.val := by
  intro h
  obtain ⟨g,copy,_,_⟩ := a.2.property.2
  have kind := ((intrinsicCorners (h ▸ copy) b.1 o).mp b.2.property.2).1
  rcases a with ⟨i,A⟩
  rcases b with ⟨j,B⟩
  change j=i at kind
  subst j
  exact hne (congrArg (Sigma.mk i) (Subtype.ext h))

/-- Any two different actual patches meet in a plane through the site's
tangent origin. The linear form is nonzero on the ambient direction space. -/
theorem separation {a b : Node X o} (ne : a≠b) :
    ∃ l : Triple →ₗ[ℝ] ℝ, (∃ z, l z≠0) ∧ ∀ v ∈ patch a ∩ patch b, l v.val=0 := by
  have ca := (corner_peak a.2.property.2).1
  have cb := (corner_peak b.2.property.2).1
  have base : (a.2.val ∩ b.2.val).Nonempty := ⟨o,ca,cb⟩
  obtain ⟨faceA,_⟩ := (X.property.faceToFace a.2.val a.2.property.1 b.2.val b.2.property.1 (cells_ne ne)).resolve_left base.ne_empty
  obtain ⟨_,proper,n,B,_,cut⟩ := faceA
  have root : n.dot o.val=B := ((Set.ext_iff.mp cut o).mp ⟨ca,cb⟩).2
  obtain ⟨x,hx,off⟩ : ∃ x∈a.2.val, n.dot x.val≠B := by
    by_contra! bad
    exact proper (cut.trans (Set.Subset.antisymm (fun _ h => h.1) (fun z h => ⟨h,bad z h⟩)))
  let l := dotMap n
  refine ⟨l,⟨flat x-flat o,?_⟩,?_⟩
  · rw [map_sub,sub_ne_zero]
    exact fun eq => off (eq.trans root)
  · rintro v ⟨⟨s,sp,sv⟩,⟨t,tp,tv⟩⟩
    let r := min s t
    have rp : 0<r := lt_min sp tp
    obtain ⟨x,hx,ex⟩ := at_smaller a rp (min_le_left _ _) sv
    obtain ⟨y,hy,ey⟩ := at_smaller b rp (min_le_right _ _) tv
    have xy := flat_inj (ex.trans ey.symm)
    have edge : n.dot x.val=B := ((Set.ext_iff.mp cut x).mp ⟨hx,xy ▸ hy⟩).2
    have eq : l (flat o+r • v.val)=l (flat o) := by rw [←ex]; exact edge.trans root.symm
    rw [map_add,map_smul] at eq
    change l (flat o)+r*l v.val=l (flat o) at eq
    exact (mul_eq_zero.mp (show r*l v.val=0 by linarith only [eq])).resolve_left rp.ne'

/-- The tangent form's unit sphere uses its induced real topology. For a
nonzero linear functional its great-circle section has no relative interior. -/
theorem greatCircle_empty (o : Point) (l : Triple →ₗ[ℝ] ℝ) (nz : ∃ w, l w≠0) :
    interior {v : Sphere o | l v.val=0}=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v inside
  obtain ⟨w,hw⟩ := nz
  have lv := @interior_subset _ _ {v : Sphere o | l v.val=0} v inside
  change l v.val=0 at lv
  have vn : v.val≠0 := by
    intro h; have u := v.property
    rw [h] at u
    norm_num [form,dot] at u
  let path (t : ℝ) := v.val+t • w
  have never (t : ℝ) : path t≠0 := by
    intro zero
    have eq := congrArg l zero
    change l (v.val+t • w)=l 0 at eq
    rw [map_add,map_smul,lv,zero_add,map_zero] at eq
    have t0 := (mul_eq_zero.mp eq).resolve_right hw
    exact vn (by simpa [path,t0] using zero)
  let normPath (t : ℝ) : Sphere o :=
    ⟨(Real.sqrt (form o (path t) (path t)))⁻¹ • path t,normalized o (never t)⟩
  have pathc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have fc : Continuous (fun d : Triple => form o d d) := by unfold form dot; fun_prop
  have np : Continuous normPath := by
    apply Continuous.subtype_mk
    exact (((fc.comp pathc).sqrt.inv₀ (fun t => (Real.sqrt_pos.mpr (positive o (never t))).ne')).smul pathc)
  have at0 : normPath 0=v := Subtype.ext (by simp [normPath,path,v.property])
  have nb : normPath ⁻¹' {v : Sphere o | l v.val=0} ∈ 𝓝 (0:ℝ) := np.continuousAt (at0 ▸ mem_interior_iff_mem_nhds.mp inside)
  obtain ⟨t,hit,ht⟩ := positive_near nb
  change l ((Real.sqrt (form o (path t) (path t)))⁻¹ • (v.val + t • w)) = 0 at hit
  rw [map_smul,map_add,map_smul,lv,zero_add] at hit
  exact (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (positive o (never t))).ne') (mul_ne_zero ht.ne' hw)) hit

theorem interiors_disjoint {a b : Node X o} (ne : a≠b) : Disjoint (interior (patch a)) (interior (patch b)) := by
  obtain ⟨l,nz,h⟩ := separation ne
  have sub : patch a ∩ patch b ⊆ {v : Sphere o | l v.val=0} := fun v m => h v m
  apply Set.disjoint_iff_inter_eq_empty.mpr
  rw [←interior_inter]
  exact Set.eq_empty_of_subset_empty ((greatCircle_empty o l nz) ▸ interior_mono sub)

#print axioms patch_covers
#print axioms separation
#print axioms interiors_disjoint
end Census.Geometry.Recovery.SiteSphere
