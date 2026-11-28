import GeometricFlagVertices

/-! The root, first neighbor and second neighbor select exactly one
proper exposed face in the flag's actual cell. These points span its
plane, in every ambient placement. -/
namespace Census.Geometry.Recovery
open Set Edge
variable {X Y : Family}

def flagTriple (f : Flag X) := corners3 f.x (f.neighbor 0) (f.neighbor 1)

private theorem contains3 {x y z : Point} {A : Cell} (hx : x∈A) (hy : y∈A) (hz : z∈A) :
    corners3 x y z ⊆ A := by
  intro t h; rcases h with h|h|h
  · exact h ▸ hx
  · exact h ▸ hy
  · exact h ▸ hz

private theorem support3 (k : Kind) {x y z : Z3} (hx : x∈sites k) (hy : y∈around k x)
    (hz : z∈around k x) (ne : y≠z) :
    ∃ F : Cell, face (solid k) F ∧
      corners3 (placedSite k x hx) (placedSite k y (List.mem_filter.mp hy).1)
        (placedSite k z (List.mem_filter.mp hz).1) ⊆ F := by
  let n := normal x y z
  let t := ip n x
  have h := of_decide_eq_true (checked hx hy hz ne)
  obtain ⟨_,_,_,_,_,_,hxY,hxZ,_,weak,strict⟩ := h
  have hs (u : Z3) (m : u ∈ sites k) : ip n u ≤ t :=
    of_decide_eq_true (List.all_eq_true.mp weak u m)
  obtain ⟨v,hv,less⟩ := List.any_eq_true.mp strict
  let N := coord k n
  let b := (t:ℝ) / (denom k)^2
  have dot (u : Z3) : N.dot (coord k u)=(ip n u:ℝ)/(denom k)^2 := dotCoord k n u
  have sup (p : Point) (hp : p∈solid k) : N.dot p.val ≤ b := by
    apply hp
    rintro y ⟨u,hu,eq⟩
    rw [eq,dot]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast hs u hu
  let H : Cell := {p | p∈solid k ∧ N.dot p.val=b}
  have on (u : Z3) (hu : u∈sites k) (eq : ip n u=t) : placedSite k u hu ∈ H := by
    refine ⟨seedSolid ⟨u,hu,rfl⟩,?_⟩
    change N.dot (coord k u)=b
    rw [dot,eq]
  have root := on x hx rfl
  have outside : placedSite k v hv ∉ H := by
    intro inside
    have e : N.dot (coord k v)=b := inside.2
    rw [dot] at e
    have val : (ip n v:ℝ)=(t:ℝ) := (div_left_inj' (sq_pos_of_pos (denomPositive k)).ne').mp e
    exact (show ip n v<t from of_decide_eq_true less).ne (by exact_mod_cast val)
  refine ⟨H,⟨⟨_,root⟩,fun e => outside (e ▸ seedSolid ⟨v,hv,rfl⟩),N,b,sup,rfl⟩,?_⟩
  exact contains3 root (on y _ hxY) (on z _ hxZ)

theorem flag_triple_face (f : Flag X) : ∃ F : Cell, face f.cell F ∧ flagTriple f ⊆ F := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨a,ha,eqA⟩ := rep copy (flag_corner f)
  obtain ⟨b,hb,eqB⟩ := rep copy (edge_corner f 0)
  obtain ⟨c,hc,eqC⟩ := rep copy (edge_corner f 1)
  have adjacent {b : Z3} (hb : b∈sites f.kind) (i : Fin 3)
      (hit : g.toEquiv (placedSite f.kind b hb)=f.neighbor i) : b ∈ around f.kind a := by
    refine List.mem_filter.mpr ⟨hb,(edge_iff_distance _ ha hb).mpr ?_⟩
    rw [← g.metric,eqA,hit]; exact f.edges i
  have diff : b ≠ c := by
    rintro rfl
    exact (by decide : (0:Fin 3)≠1) (f.separate (eqB.symm.trans eqC))
  obtain ⟨F,fac,sub⟩ := support3 f.kind ha (adjacent hb 0 eqB) (adjacent hc 1 eqC) diff
  refine ⟨g.toEquiv '' F,copy ▸ MetricHalfspace.face_image g fac,?_⟩
  apply contains3
  · exact eqA ▸ mem_image_of_mem g.toEquiv (sub (by simp [corners3]))
  · exact eqB ▸ mem_image_of_mem g.toEquiv (sub (by simp [corners3]))
  · exact eqC ▸ mem_image_of_mem g.toEquiv (sub (by simp [corners3]))

theorem flag_plane (f : Flag X) : codimensionOne (flagTriple f) := by
  obtain ⟨F,fac,sub⟩ := flag_triple_face f
  apply points_codim fac sub
  have d (i : Fin 3) : f.x ≠ f.neighbor i := by
    intro eq
    have h := f.edges i
    rw [← eq,selfCosh] at h; norm_num at h
  exact not_collinear_peaks (corner_peak (flag_corner f)) (corner_peak (edge_corner f 0))
    (corner_peak (edge_corner f 1)) (d 0) (d 1) (fun e => (by decide : (0:Fin 3)≠1) (f.separate e))

def flagFacet (f : Flag X) : Cell := {x | x ∈ f.cell ∧ flat x ∈ chartSpan (flagTriple f)}

theorem selected_face (f : Flag X) : face f.cell (flagFacet f) ∧ flagTriple f ⊆ flagFacet f ∧
    codimensionOne (flagFacet f) := by
  obtain ⟨F,fac,sub⟩ := flag_triple_face f
  have c := flag_plane f
  have eq : F=flagFacet f := (face_geometry c sub fac).1
  refine ⟨eq ▸ fac,eq ▸ sub,?_⟩
  have same : chartSpan (flagFacet f) = chartSpan (flagTriple f) := by
    apply le_antisymm _ (affineSpan_mono ℝ (image_mono (eq ▸ sub)))
    apply affineSpan_le_of_subset_coe
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  change IsCoatom (chartSpan (flagFacet f))
  rwa [same]

theorem selected_unique {f : Flag X} {F : Cell} (exposed : face f.cell F) (inc : flagTriple f ⊆ F) :
    F=flagFacet f := (face_geometry (flag_plane f) inc exposed).1

theorem selected_maps (g : Motion) (m : maps g X Y) (f : Flag X) :
    g.toEquiv '' flagFacet f=flagFacet (mapsFlag g m f) := by
  apply selected_unique (MetricHalfspace.face_image g (selected_face f).1)
  change corners3 (g.toEquiv f.x) (g.toEquiv (f.neighbor 0)) (g.toEquiv (f.neighbor 1)) ⊆ _
  apply contains3 <;> apply mem_image_of_mem <;> apply (selected_face f).2.1 <;> simp [flagTriple,corners3]

def Flag.incidence {X : Tiling} (f : Flag X.val) : FacetIncidence X :=
  ⟨f.cell,flagFacet f,f.memberX,(selected_face f).1,(selected_face f).2.2⟩

#print axioms selected_face
#print axioms selected_maps
end Census.Geometry.Recovery
