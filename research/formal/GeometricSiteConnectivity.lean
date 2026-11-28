import GeometricSiteGallery

namespace Census.Geometry.Recovery.Machine
open Set
variable {X : Tiling} {o : Point}

private theorem crosses_link (u : AtSite X.val o) : linked (node u) (node (siteMove 2 u)) := by
  let f := u.val
  let h := FacetRank.next f
  have a := FacetRank.step f
  have ne : f.cell≠h.cell := fun eq => (Flag.incidence f).incident.2.1 (a.cell.symm.trans eq.symm)
  let here (i : Fin 3) : Neighbors f.kind f.cell o :=
    ⟨f.neighbor i,Edge.edge_corner f i,Eq.mp (congrArg (fun x => coshSq x (f.neighbor i)=64) u.property) (f.edges i)⟩
  have both : o ∈ h.cell := by
    have v := (corner_peak (Edge.flag_corner h)).1
    exact Eq.mp (congrArg (fun p => p∈h.cell) (a.root.trans u.property)) v
  refine ⟨ne,here 0,here 1,fun e => (by decide : (0:Fin 3)≠1) (f.separate (congrArg Subtype.val e)),both,?_,?_⟩
  · change f.neighbor 0∈h.cell
    rw [← a.first]; exact (corner_peak (Edge.edge_corner h 0)).1
  · change f.neighbor 1∈h.cell
    rw [← a.second]; exact (corner_peak (Edge.edge_corner h 1)).1

theorem site_path_iff {u v : AtSite X.val o} : SitePath u v ↔ CellPath (node u) (node v) := by
  refine ⟨?_,lift_cell_path⟩
  intro p
  induction p with
  | rel u v r =>
    obtain ⟨r,rfl⟩ := r
    fin_cases r
    · exact .refl _
    · exact .refl _
    · exact .rel _ _ (crosses_link u)
  | refl u => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h j => exact .trans _ _ _ h j

abbrev StatePath (X : Tiling) (s t : State X) :=
  Relation.EqvGen (fun u v : State X => ∃ r : Fin 4, r≠0 ∧ rank X r u=v) s t

private theorem projected {u v : AtSite X.val o} (p : SitePath u v) :
    StatePath X (project u.val) (project v.val) := by
  induction p with
  | rel u v r =>
    obtain ⟨r,rfl⟩ := r
    apply Relation.EqvGen.rel
    fin_cases r
    · exact ⟨1,by decide,projects 1 u.val⟩
    · exact ⟨2,by decide,projects 2 u.val⟩
    · exact ⟨3,by decide,projects 3 u.val⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h j => exact .trans _ _ _ h j

theorem root_rep (X : Tiling) {o : Point} (ho : site X.val o) (s : State X) :
    ∃ u : AtSite X.val o, project u.val=s := by
  induction s using Quotient.inductionOn with
  | _ f =>
    obtain ⟨g,m,atO⟩ := X.property.vertexTransitive f.x f.isSite o ho
    exact ⟨⟨mapsFlag g m f,atO⟩,Eq.symm (Quotient.sound (show (flagOrbits X.val).r f (mapsFlag g m f) from
      ⟨g,m,rfl,rfl,rfl,fun _ => rfl⟩))⟩

/-- It suffices to connect the 56 incident cells at any one site by
the actual three-shared-vertex test. Vertex transitivity then gives
connectivity of the whole full-symmetry machine without rank zero. -/
theorem graph_reduction (ho : site X.val o) (connected : ∀ a b : Node X o, CellPath a b)
    (s t : State X) : StatePath X s t := by
  obtain ⟨u,rfl⟩ := root_rep X ho s
  obtain ⟨v,rfl⟩ := root_rep X ho t
  exact projected (lift_cell_path (connected (node u) (node v)))

#print axioms site_path_iff
#print axioms graph_reduction
end Census.Geometry.Recovery.Machine
