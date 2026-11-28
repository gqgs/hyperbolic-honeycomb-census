import GeometricMarkedCell
import GeometricFacetThird
import GeometricMirrorAction
import GeometricGlobalGraph
import EndpointLanguageInverse

namespace Census.Geometry.Recovery.Gallery
open Machine MarkedCell Set UniversalCell
variable {X Y : Tiling}

/-- Spatial agreement of two flags may be tested before the underlying
tilings are known to coincide. -/
structure Placed {A B : Family} (f : Flag A) (h : Flag B) : Prop where
  kind : f.kind=h.kind
  cell : f.cell=h.cell
  root : f.x=h.x
  tips : ∀ i,f.neighbor i=h.neighbor i

private theorem internal {A B : Family} {f : Flag A} {h : Flag B} (p : Placed f h) (r : Fin 3) :
    Placed (inside r f) (inside r h) := by
  obtain ⟨g,a⟩ := naming f
  have b : Names _ g h (canonical (flagType f)) := ⟨p.kind.symm.trans a.kind,p.cell.symm.trans a.copy,
    a.good,by rw [←p.root]; exact a.base,fun i => by rw [←p.tips i]; exact a.tips i⟩
  have u := a.inside r
  have v := b.inside r
  exact ⟨u.kind.trans v.kind.symm,u.copy.trans v.copy.symm,
    g.toEquiv.symm.injective (Subtype.ext (u.base.trans v.base.symm)),
    fun i => g.toEquiv.symm.injective (Subtype.ext ((u.tips i).trans (v.tips i).symm))⟩

theorem step {f : Flag X.val} {h : Flag Y.val} (p : Placed f h) (r : Fin 4)
    (tag : flagType (move r f)=flagType (move r h)) : Placed (move r f) (move r h) := by
  fin_cases r
  · exact internal p 0
  · exact internal p 1
  · exact internal p 2
  · let F := FacetRank.next f
    let H := FacetRank.next h
    have m : F.kind=H.kind := ((matching F H).mp tag).choose_spec.1.kind
    have a := FacetRank.step f
    have b := FacetRank.step h
    have base : F.x=H.x := a.root.trans (p.root.trans b.root.symm)
    have all (i : Fin 3) : F.neighbor i=H.neighbor i := by
      fin_cases i
      · exact a.first.trans ((p.tips 0).trans b.first.symm)
      · exact a.second.trans ((p.tips 1).trans b.second.symm)
      · exact SiteSphere.opposite_third f h p.cell p.root (p.tips 0) (p.tips 1) m tag
    exact ⟨m,cell_of_tips base all,base,all⟩

def Same {X Y : Tiling} (f : Flag X.val) (h : Flag Y.val) : Prop :=
  ∀ w : List (Fin 4), flagType (run (move (X:=X)) f w)=flagType (run (move (X:=Y)) h w)

theorem walk_placed {f : Flag X.val} {h : Flag Y.val} (p : Placed f h) (same : Same f h)
    (w : List (Fin 4)) : Placed (run (move (X:=X)) f w) (run (move (X:=Y)) h w) := by
  induction w generalizing f h with
  | nil => exact p
  | cons r w ih => exact ih (step p r (same [r])) (fun t => same (r::t))

private theorem reachable (f h : Flag X.val) : ∃ w, run (move (X:=X)) f w=h := by
  let R (u v : Flag X.val) := ∃ w,run (move (X:=X)) u w=v
  have join {i j k} (a : R i j) (b : R j k) : R i k := by
    obtain ⟨s,rfl⟩ := a; obtain ⟨t,rfl⟩ := b
    exact ⟨s++t,UniversalCell.append ..⟩
  have pair {u v : Flag X.val} (z : GlobalPath u v) : R u v ∧ R v u := by
    induction z with
    | rel i j edge =>
      obtain ⟨r,rfl⟩ := edge
      exact ⟨⟨[r],rfl⟩,⟨[r],move_involutive r i⟩⟩
    | refl i => exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
    | symm _ _ _ a => exact a.symm
    | trans _ _ _ _ _ a b => exact ⟨join a.1 b.1,join b.2 a.2⟩
  exact (pair (flags_connected X f h)).1

private theorem subset {f : Flag X.val} {h : Flag Y.val} (p : Placed f h) (same : Same f h) :
    X.val ⊆ Y.val := by
  intro c hc
  obtain ⟨u,hu⟩ := flag_at_cell X ⟨c,hc⟩
  obtain ⟨w,hw⟩ := reachable f u
  have eq := (walk_placed p same w).cell
  rw [hw,hu] at eq
  change c=(run (move (X:=Y)) h w).cell at eq
  rw [eq]
  exact (run (move (X:=Y)) h w).memberX

theorem equal_of_placed {f : Flag X.val} {h : Flag Y.val} (p : Placed f h) (same : Same f h) :
    X.val=Y.val := Set.Subset.antisymm (subset p same)
      (subset ⟨p.kind.symm,p.cell.symm,p.root.symm,fun i => (p.tips i).symm⟩ (fun w => (same w).symm))

private theorem covariant (g : Motion) (m : maps g X.val Y.val)
    (r : Fin 4) (f : Flag X.val) : move r (mapsFlag g m f)=mapsFlag g m (move r f) := by
  have eq := EndpointLanguage.physicalRank_motion g m r f
  have defeq (T : Tiling) (j : Fin 4) (x : Flag T.val) :
      EndpointLanguage.physicalRank T j x=move j x := by fin_cases j <;> rfl
  rwa [defeq,defeq] at eq

private theorem walk_motion (g : Motion) (m : maps g X.val Y.val) (f : Flag X.val) (w : List (Fin 4)) :
    run (move (X:=Y)) (mapsFlag g m f) w=mapsFlag g m (run (move (X:=X)) f w) := by
  induction w generalizing f with
  | nil => rfl
  | cons r w ih =>
    change run _ (move r (mapsFlag g m f)) w=mapsFlag _ _ (run _ (move r f) w)
    rw [covariant,ih]

theorem motion_same (g : Motion) (m : maps g X.val Y.val) (f : Flag X.val) : Same f (mapsFlag g m f) := by
  intro w
  rw [walk_motion]
  exact type_invariant (g:=g) (fun i => rfl)

private theorem flag_ext {A : Family} {a b : Flag A} (k : a.kind=b.kind) (c : a.cell=b.cell)
    (x : a.x=b.x) (n : ∀ i,a.neighbor i=b.neighbor i) : a=b := by
  have := funext n
  cases a; cases b; congr

/-- Rooted four-rank metric languages are complete invariants on arbitrary
eligible tilings. The forward direction begins with the unique alignment of
one actual cell and propagates it through physical faces. -/
theorem rooted_iff (f : Flag X.val) (h : Flag Y.val) :
    Same f h ↔ ∃ g : Motion, maps g X.val Y.val ∧ Match g f h := by
  constructor
  · intro same
    obtain ⟨g,matchCell,_⟩ := (matching f h).mp (same [])
    let U : Tiling := ⟨Orientation.imageFamily g X.val,Orientation.eligible_image_any X g⟩
    have mu : maps g X.val U.val := Orientation.image_maps g X.val
    let u := mapsFlag g mu f
    have p : Placed u h := ⟨matchCell.kind,matchCell.cell,matchCell.root,matchCell.tips⟩
    have lang : Same u h := fun w => ((motion_same g mu f) w).symm.trans (same w)
    have eq := equal_of_placed p lang
    exact ⟨g,eq ▸ mu,matchCell⟩
  · rintro ⟨g,m,s⟩
    have eq : mapsFlag g m f=h := flag_ext s.kind s.cell s.root s.tips
    exact eq ▸ motion_same g m f

#print axioms equal_of_placed
#print axioms rooted_iff
end Census.Geometry.Recovery.Gallery
