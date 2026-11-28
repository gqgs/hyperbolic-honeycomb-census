import GeometricLocalCones
import GeometricMaterialHull

namespace Census.Geometry.Recovery.Machine
open Set Edge Projective
variable {X : Tiling} {o : Point}

private def normal4 (n : V) (b : ℝ) : R4 := four n.x n.y n.z (-b)
private theorem eval4 (n : V) (b : ℝ) (p : Point) :
    linear (normal4 n b) (hom p.val)=n.dot p.val-b := by
  simp [linear,hom,normal4,four,V.dot,Fin.sum_univ_four,sub_eq_add_neg]

/-- If two distinct site cells fail the three-shared-vertex test, their
entire intersection is confined to a single line through the site. -/
theorem thin_contact {a b : Node X o} (ne : a.2.val≠b.2.val) (bad : ¬linked a b) :
    ∃ y : Point, flat '' (a.2.val ∩ b.2.val) ⊆ affineSpan ℝ ({flat o,flat y} : Set Triple) := by
  classical
  let f := (atNode a (three a.2.property.2).some).val
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
  let F := a.2.val ∩ b.2.val
  have root : o∈F := ⟨(corner_peak a.2.property.2).1,(corner_peak b.2.property.2).1⟩
  have fac := ((X.property.faceToFace a.2.val a.2.property.1 b.2.val b.2.property.1 ne).resolve_left
    (show F.Nonempty from ⟨o,root⟩).ne_empty).1
  have pull := MetricHalfspace.face_image g.inv fac
  change face (g.toEquiv.symm '' a.2.val) (g.toEquiv.symm '' F) at pull
  have ca : modelCopy a.2.val a.1 g := copy
  rw [ca,g.toEquiv.symm_image_image] at pull
  obtain ⟨_,_,n,c,upper,cut⟩ := pull
  let T := {p : Point | seed a.1 p ∧ linear (normal4 n c) (hom p.val)=0}
  have native : n.dot (coord a.1 w.root)=c := by
    have mem := mem_image_of_mem g.toEquiv.symm root
    rw [cut] at mem
    exact h.base ▸ mem.2
  have bound (z : Z3) (hz : z∈sites a.1) : n.dot (coord a.1 z)≤n.dot (coord a.1 w.root) :=
    native.symm ▸ upper (placedSite a.1 z hz) (seedSolid ⟨z,hz,rfl⟩)
  let active (i : Fin 3) := n.dot (coord a.1 (ray w i)) = c
  have inB (i : Fin 3) (present : active i) : f.neighbor i ∈ b.2.val := by
    have mem : g.toEquiv.symm (f.neighbor i) ∈ g.toEquiv.symm '' F := by
      rw [cut]; exact ⟨seedSolid ⟨_,(List.mem_filter.mp (h.good.2.1 i)).1,h.tips i⟩,(h.tips i) ▸ present⟩
    exact ((g.toEquiv.symm.injective.mem_set_image).mp mem).2
  have atMost {i j : Fin 3} (pi : active i) (pj : active j) : i=j := by
    by_contra distinct
    let tip (r : Fin 3) : Neighbors a.1 a.2.val o :=
      ⟨f.neighbor r,Edge.edge_corner f r,f.edges r⟩
    exact bad ⟨ne,tip i,tip j,fun e => distinct (f.separate (congrArg Subtype.val e)),root.2,inB i pi,inB j pj⟩
  let j := if ex : ∃ i, active i then ex.choose else 0
  have unique {i : Fin 3} (act : active i) : i=j := by
    have ex : ∃ i, active i := ⟨i,act⟩
    dsimp [j]; rw [dif_pos ex]; exact atMost act ex.choose_spec
  have either {z : Z3} (hs : z∈sites a.1) (eq : n.dot (coord a.1 z)=c) :
      z=w.root ∨ z=ray w j := by
    by_cases at0 : z=w.root
    · exact Or.inl at0
    right
    have nearby : z∈around a.1 w.root := by
      by_contra far
      obtain ⟨i,t,idiff,p,q⟩ := two_active h.good hs bound (eq.trans native.symm) at0 far
      exact idiff (atMost (p.trans native) (q.trans native))
    have full : ∃ r : Fin 3, ray w r=z := by
      let AN := {y : Z3 // y∈around a.1 w.root}
      let e : Fin 3 → AN := fun i => ⟨ray w i,h.good.2.1 i⟩
      have fin : Nonempty (Fin 3 ≃ AN) :=
        ⟨((finCongr (everySiteHasThreeEdges a.1 h.good.1)).symm.trans
          (List.Nodup.getEquiv _ ((sites_nodup a.1).filter _)))⟩
      let order := fin.some
      have inj : Function.Injective e := fun i t ht => h.good.2.2 i t (congrArg Subtype.val ht)
      obtain ⟨r,hr⟩ := (Finite.injective_iff_surjective.mp (order.symm.injective.comp inj)) (order.symm ⟨z,nearby⟩)
      exact ⟨r,congrArg Subtype.val (order.symm.injective hr)⟩
    obtain ⟨r,rfl⟩ := full
    exact congrArg (ray w) (unique eq)
  let y := f.neighbor j
  have thin : flat '' (g.toEquiv '' T) ⊆ ({flat o,flat y} : Set Triple) := by
    rintro _ ⟨_,⟨p,t,rfl⟩,rfl⟩
    obtain ⟨z,hz,coords⟩ := t.1
    have e := t.2
    rw [eval4,sub_eq_zero,coords] at e
    rcases either hz e with rfl|rfl
    · left
      exact congrArg flat (g.toEquiv.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext (coords.trans h.base.symm)))
    · right
      exact congrArg flat (g.toEquiv.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext (coords.trans (h.tips j).symm)))
  have finite : T.Finite := (finiteModelSites a.1).subset fun _ t => t.1
  have rt : g.toEquiv.symm o∈T :=
    ⟨⟨_,h.good.1,h.base⟩,(eval4 _ _ _) ▸ sub_eq_zero.mpr (h.base.symm ▸ native)⟩
  refine ⟨y,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have held := mem_image_of_mem g.toEquiv.symm hp
  rw [cut] at held
  have mem : g.toEquiv.symm p∈hull T := by
    apply SiteSolids.exposed_vertices {z | seed a.1 z} (finiteModelSites a.1) (normal4 n c)
    · intro z hz; rw [eval4]; exact sub_nonpos.mpr (upper z (seedSolid hz))
    · exact (solid_hull _) ▸ held.1
    · rw [eval4,held.2,sub_self]
  have actual := hull_transport finite ⟨_,rt⟩ mem g
  rw [g.toEquiv.apply_symm_apply] at actual
  exact convexHull_subset_affineSpan (𝕜:=ℝ) _ (convexHull_mono thin actual)

#print axioms thin_contact
end Census.Geometry.Recovery.Machine
