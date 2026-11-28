import GeometricMachineTypes

namespace Census.Geometry.Recovery.Machine
open Set Edge

private theorem result_plane {k : Kind} (x a b : Z3) (n : V) :
    n.dot (coord k (result k x a b)) = n.dot (coord k b)+
      (((Edge.cosine k a b-8)/7 : Int):ℝ) * (n.dot (coord k a)-n.dot (coord k x)) := by
  unfold result parallelStep coord V.dot
  push_cast; ring

theorem next_tip_in_facet {X : Family} (f : Flag X) : (Edge.next f).neighbor 1 ∈ flagFacet f := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨w,h⟩ := has_name (f:=f) rfl copy
  obtain ⟨_,_,n,b,support,cut⟩ := (selected_face f).1
  obtain ⟨m,c,_,on⟩ := MetricHalfspace.affine_transport g.inv n f.x
  have root : n.dot f.x.val=b := (cut ▸ (selected_face f).2.1 (by simp [flagTriple,corners3])).2
  have atTip (i : Fin 3) (mem : f.neighbor i ∈ flagTriple f) : n.dot (f.neighbor i).val=n.dot f.x.val :=
    ((show f.neighbor i ∈ {p | p∈f.cell ∧ n.dot p.val=b} from cut ▸ (selected_face f).2.1 mem).2).trans root.symm
  have inside (p : Point) (eq : n.dot p.val=n.dot f.x.val) : m.dot (g.toEquiv.symm p).val=c := (on p).mp eq
  have ox := inside _ rfl
  have oa := inside _ (atTip 0 (by simp [flagTriple,corners3]))
  have ob := inside _ (atTip 1 (by simp [flagTriple,corners3]))
  rw [h.base] at ox
  rw [h.tips 0] at oa
  rw [h.tips 1] at ob
  have head : m.dot (g.toEquiv.symm ((Edge.next f).neighbor 1)).val=c := by
    rw [h.zero.tips 1]
    change m.dot (coord f.kind (result f.kind w.root w.first w.second))=c
    rw [result_plane,show m.dot (coord f.kind w.first)=c from oa,
      show m.dot (coord f.kind w.second)=c from ob,ox]; ring
  rw [cut]
  have cellMember := (corner_peak (edge_corner (Edge.next f) 1)).1
  rw [(Edge.across f).cell] at cellMember
  exact ⟨cellMember,((on _).mpr head).trans root⟩

theorem zero_facet {X : Family} (f : Flag X) : flagFacet (Edge.next f)=flagFacet f := by
  have a := Edge.across f
  apply Eq.symm
  apply selected_unique (by rw [a.cell]; exact (selected_face f).1)
  change {(Edge.next f).x,(Edge.next f).neighbor 0,(Edge.next f).neighbor 1} ⊆ flagFacet f
  rw [a.root,a.head]
  intro z hz
  rcases hz with h|h|h
  · exact h ▸ (selected_face f).2.1 (by simp [flagTriple,corners3])
  · exact h ▸ (selected_face f).2.1 (by simp [flagTriple,corners3])
  · exact h ▸ next_tip_in_facet f

theorem commute03 {X : Tiling} (f : Flag X.val) :
    FacetRank.next (Edge.next f)=Edge.next (FacetRank.next f) := by
  let h := FacetRank.next f
  have b : FacetRank.Across f h := FacetRank.step f
  have a := Edge.across f
  have d := Edge.across h
  have equal : Flag.incidence (Edge.next f)=Flag.incidence f := FacetIncidence.ext a.cell (zero_facet f)
  apply FacetRank.deterministic (FacetRank.step _)
  refine ⟨?_,(d.root.trans b.first).trans a.root.symm,(d.head.trans b.root).trans a.head.symm,?_⟩
  · rw [equal,d.cell,b.cell]
  obtain ⟨g,copy,_,_⟩ := h.cornerFrame
  have fc : face h.cell (flagFacet f) := by rw [b.cell]; exact (Flag.incidence f).opposite.exposed
  have sub : flagFacet f ⊆ f.cell := by
    change (Flag.incidence f).facet ⊆ (Flag.incidence f).cell
    rw [← (Flag.incidence f).incident.2.2.1]; exact inter_subset_left
  have co := across_corner (edge_corner (Edge.next f) 1) copy fc (by rw [a.cell]; exact sub) (next_tip_in_facet f)
  have old := a.choice 1 (by decide)
  have good : Pick h.kind h.cell h.x (h.neighbor 0) (h.neighbor 1) ((Edge.next f).neighbor 1) := by
    rw [b.root,b.first,b.second]
    exact ⟨co,old.2⟩
  exact (unique_pick (flag_corner h) (edge_corner h 0) (edge_corner h 1) (h.edges 0) (h.edges 1)
    (fun e => (by decide : (0:Fin 3)≠1) (h.separate e))).unique (d.choice 1 (by decide)) good

#print axioms commute03
end Census.Geometry.Recovery.Machine
