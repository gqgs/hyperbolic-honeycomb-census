import Mathlib.Analysis.Normed.Module.Convex
import GeometricThinContacts
import GeometricAvoidLines

/-! Connectivity of the real site graph. Each incident cell meets
every small neighborhood of its root in an open three-dimensional
patch. Removing all the finitely many lines containing nonadjacent
pairwise contacts leaves a preconnected neighborhood still meeting
every cell. Its closed cell pieces cannot split into two families. -/
namespace Census.Geometry.Recovery.Machine
open Set Filter Topology
variable {X : Tiling} {o : Point}

private theorem node_of_cell {a b : Node X o} (h : a.2.val=b.2.val) : a=b := by
  obtain ⟨g,copy,_,_⟩ := a.2.property.2
  have kind := ((intrinsicCorners (h ▸ copy) b.1 o).mp b.2.property.2).1
  rcases a with ⟨i,A⟩; rcases b with ⟨j,B⟩
  change j=i at kind
  subst j; exact congrArg (Sigma.mk i) (Subtype.ext h)

private theorem open_patch (a : Node X o) {U : Set Triple} (op : IsOpen U) (root : flat o∈U) :
    (U ∩ interior (flat '' a.2.val)).Nonempty := by
  let f := (atNode a (three a.2.property.2).some).val
  have c := cell_convex X a.2.property.1
  have span : chartSpan a.2.val=⊤ := (face_geometry (flag_plane f) (selected_face f).2.1 (selected_face f).1).2
  have interiorNon := c.interior_nonempty_iff_affineSpan_eq_top.mpr span
  have mem : flat o∈closure (interior (flat '' a.2.val)) := by
    rw [c.closure_interior_eq_closure_of_nonempty_interior interiorNon]
    exact subset_closure (mem_image_of_mem _ (corner_peak a.2.property.2).1)
  exact mem_closure_iff.mp mem U op root

private theorem coordinate_star (ho : site X.val o) :
    ∃ r : ℝ, 0<r ∧ ∀ z ∈ Metric.ball (flat o) r, ∃ a : Node X o, z∈flat '' a.2.val := by
  obtain ⟨S,sh,loc⟩ := incident_neighborhood X o
  have op : IsOpenMap flat := ballOpen.isOpenMap_subtype_val.comp coordinateHomeomorph.isOpenMap
  have nh : flat '' interior S ∈ 𝓝 (flat o) :=
    (op _ isOpen_interior).mem_nhds (mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr sh))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp nh
  refine ⟨r,hr,?_⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := sub hz
  obtain ⟨B,hb,held⟩ := X.property.covers p
  obtain ⟨k,ko⟩ := material_cell_at_site ho hb (loc p (interior_subset hp) B hb held)
  exact ⟨⟨k,B,hb,ko⟩,mem_image_of_mem _ held⟩

theorem site_graph_connected (ho : site X.val o) (a b : Node X o) : CellPath a b := by
  classical
  by_contra off
  letI : Finite (Node X o) := (Nat.card_pos_iff.mp (by rw [node_count X ho]; decide : 0<Nat.card (Node X o))).2
  letI := Fintype.ofFinite (Node X o)
  let contact (s t : Node X o) : Triple :=
    if h : s.2.val≠t.2.val ∧ ¬linked s t then flat (thin_contact h.1 h.2).choose else flat o
  let rays := Finset.univ.image (fun ab : Node X o × Node X o => contact ab.1 ab.2)
  let pieces (p : Node X o → Prop) : Set Triple := ⋃ t : {u : Node X o // p u}, flat '' t.val.2.val
  have closed (p : Node X o → Prop) : IsClosed (pieces p) :=
    isClosed_iUnion_of_finite fun t => ((compactCell X t.val.2.property.1).image flatContinuous).isClosed
  let first := pieces (CellPath a)
  let last := pieces (fun v => ¬CellPath a v)
  obtain ⟨r,hr,cover⟩ := coordinate_star ho
  let U := Metric.ball (flat o) r
  let V := safe (flat o) rays U
  have conn : IsPreconnected V := safe_preconnected _ _ Metric.isOpen_ball (convex_ball _ _)
  have all : V ⊆ first ∪ last := by
    intro x hx
    obtain ⟨t,ht⟩ := cover x hx.1
    by_cases side : CellPath a t
    · exact Or.inl (mem_iUnion.mpr ⟨⟨t,side⟩,ht⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨t,side⟩,ht⟩)
  have meets (t : Node X o) : (V ∩ (flat '' t.2.val)).Nonempty := by
    obtain ⟨x,⟨xu,xt⟩,xs⟩ := exists_safe (flat o) rays (Metric.isOpen_ball.inter isOpen_interior)
      (open_patch t Metric.isOpen_ball (Metric.mem_ball_self hr))
    exact ⟨x,⟨xu,xs⟩,interior_subset xt⟩
  obtain ⟨xa,inA,ownA⟩ := meets a
  obtain ⟨xb,inB,ownB⟩ := meets b
  obtain ⟨z,hz,sa,sb⟩ := isPreconnected_closed_iff.mp conn first last (closed _) (closed _) all
    ⟨xa,inA,mem_iUnion.mpr ⟨⟨a,.refl _⟩,ownA⟩⟩ ⟨xb,inB,mem_iUnion.mpr ⟨⟨b,off⟩,ownB⟩⟩
  obtain ⟨⟨c,hc⟩,p,hp,rfl⟩ := mem_iUnion.mp sa
  obtain ⟨⟨d,hd⟩,q,hq,eq⟩ := mem_iUnion.mp sb
  obtain rfl := flat_inj eq
  have diff : c.2.val≠d.2.val := fun eq => hd (node_of_cell eq ▸ hc)
  have no : ¬linked c d := fun h => hd (.trans _ _ _ hc (.rel _ _ h))
  have ray : contact c d ∈ rays := Finset.mem_image.mpr ⟨(c,d),Finset.mem_univ _,rfl⟩
  apply hz.2 (contact c d) ray
  change flat q ∈ affineSpan ℝ ({flat o, contact c d} : Set Triple)
  dsimp [contact]; rw [dif_pos ⟨diff,no⟩]
  exact (thin_contact diff no).choose_spec ⟨q,⟨hp,hq⟩,rfl⟩

theorem states_connected (X : Tiling) (a b : State X) : StatePath X a b := by
  obtain ⟨o,ho⟩ := site_exists X
  exact graph_reduction ho (site_graph_connected ho) a b

theorem physical_flags_at_site_connected (u v : AtSite X.val o) : SitePath u v :=
  lift_cell_path (site_graph_connected (u.property ▸ u.val.isSite) (node u) (node v))

#print axioms site_graph_connected
#print axioms states_connected
end Census.Geometry.Recovery.Machine
