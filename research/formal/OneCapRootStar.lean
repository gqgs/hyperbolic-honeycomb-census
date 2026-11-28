import OneCapRootChecks
import OneCapCoarseFamily
import OneCapPhysicalMetric
import OneCapResidueAtlas

/-! The rank-zero residue, regarded as actual placed model solids. A
gallery through the origin cannot cross the facet opposite the origin.
All such galleries therefore follow the finite rank-zero automaton;
explicit galleries from its initial row realize every canonical owner. -/
namespace Census.OneCap.Coarse
open Geometry Projective SiteSolids PrimalOrbit Set EndpointContinuation FlagDevelopment.Models
open OneCap.Physical
namespace Root
open RootData

private theorem seedRep (f : Fin 56) (z : Z3) (hz : z ∈ sitesOf f) :
    Represents ((motion physical f).toEquiv (placedSite _ z hz)) (column f z) :=
  ⟨rawTime_pos (physical.motions _) _ z hz,placedHom (physical.motions _) _ z hz⟩

private theorem seedEq (k : Key) (z : Z3) (hz : z ∈ sitesOf (src k)) :
    ∃ hw : toSite k z ∈ sitesOf (dst k),
      (ResidueData.rowMotion (matId k)).toEquiv
        ((motion physical (src k)).toEquiv (placedSite _ z hz)) =
        (motion physical (dst k)).toEquiv (placedSite _ (toSite k z) hw) := by
  obtain ⟨h,matchSite⟩ := of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (entry_checked k)).1 z hz)
  exact ⟨h,represents_unique
    (represents_act (ResidueData.validPlacement (matId k)).forwardSim (seedRep _ _ hz) matchSite)
    (seedRep _ _ h)⟩

private theorem seedSets (k : Key) : (ResidueData.rowMotion (matId k)).toEquiv ''
    placedSeeds physical (src k) = placedSeeds physical (dst k) := by
  ext x
  constructor
  · rintro ⟨_,⟨y,⟨z,hz,hy⟩,rfl⟩,rfl⟩
    have eq : y = placedSite _ z hz := Subtype.ext hy
    subst y
    obtain ⟨hw,same⟩ := seedEq k z hz
    exact ⟨_,⟨_,hw,rfl⟩,same.symm⟩
  · rintro ⟨y,⟨z,hz,hy⟩,rfl⟩
    have eq : y = placedSite _ z hz := Subtype.ext hy
    subst y
    obtain ⟨hs,inv⟩ := of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (entry_checked k)).2 z hz)
    obtain ⟨hw,same⟩ := seedEq k (fromSite k z) hs
    refine ⟨_,⟨_,⟨_,hs,rfl⟩,rfl⟩,same.trans ?_⟩
    apply congrArg (motion physical (dst k)).toEquiv
    exact Subtype.ext (congrArg (coord (setup0.kind (dst k))) inv)

theorem owner_eq {e : Fin 2} (i : ResidueData.Row e 0) :
    held (ResidueData.actualFrame (ResidueData.frame i)) (ResidueData.state i) =
      rootCell (dst (key i)) := by
  change (ResidueData.rowMotion _).toEquiv '' rootCell (Physical.owner _) = _
  rw [← (read_row e i).1,← (read_row e i).2]
  unfold rootCell
  rw [cellHull,cellHull]
  exact (image_hull (ResidueData.validPlacement _) _).trans (congrArg hull (seedSets (key i)))

private theorem first_frame (e : Fin 2) :
    ResidueData.actualFrame (ResidueData.frame (start e)) = 1 := by
  apply Subtype.ext
  exact ResidueFan.lifts_unique (ResidueData.row_lifts _) (ResidueFan.lifts_id
    (d:=1) (by decide) (first_row e).2)

/-- Read an arbitrary positive-rank gallery in the finite atlas and recover
both the abstract state and its actual projective frame. -/
theorem read_word {e : Fin 2} (u : (system e).Lift 0) (i : ResidueData.Row e 0)
    (hs : u.val.1 = ResidueData.state i)
    (hf : u.val.2 = ResidueData.actualFrame (ResidueData.frame i))
    (w : List (Fin 4)) (off : 0 ∉ w) :
    (finish u w).val.1 = ResidueData.state (w.foldl ResidueData.nextRow i) ∧
    (finish u w).val.2 = ResidueData.actualFrame (ResidueData.frame (w.foldl ResidueData.nextRow i)) := by
  induction w generalizing u i with
  | nil => exact ⟨hs,hf⟩
  | cons r w ih =>
    have hr : r ≠ 0 := fun eq => off (List.mem_cons.mpr (Or.inl eq.symm))
    apply ih ((system e).rank 0 r u) (ResidueData.nextRow i r)
    · change next e u.val.1 r = _
      rw [hs,(ResidueData.edge_checked e 0 i r hr).1]
    · change u.val.2 * (system e).shift r u.val.1 = _
      rw [hf,hs,ResidueData.atlas_product e 0 i r hr]
    · exact fun h => off (List.mem_cons_of_mem _ h)

theorem word_owner (e : Fin 2) (w : List (Fin 4)) (off : 0 ∉ w) :
    owner (finish ((system e).base 0) w) =
      rootCell (dst (key (w.foldl ResidueData.nextRow (start e)))) := by
  obtain ⟨hs,hf⟩ := read_word ((system e).base 0) (start e) (first_row e).1.symm (first_frame e).symm w off
  unfold owner
  rw [hs,hf]
  exact owner_eq _

theorem every_rootCell (e : Fin 2) (f : Fin 56) : rootCell f ∈ family e 0 := by
  exact ⟨_,(word_owner e (gallery f) (reaches e f).1).trans (congrArg rootCell (reaches e f).2)⟩
end Root

/-- Exactly the 56 prescribed model copies meet the distinguished vertex.
The hypotheses are the global flag development and rank-three assembly. -/
theorem atOrigin {e : Fin 2} (W : ∀ u : (system e).Lift 0, (models e).Window u)
    (injective : Function.Injective ((models e).panels W).develop) (assembly : Assembles e 0) (A : Cell) :
    A ∈ family e 0 ∧ origin ∈ A ↔ ∃ f : Fin 56, A = rootCell f := by
  constructor
  · rintro ⟨⟨u,rfl⟩,hit⟩
    obtain ⟨s,hs,on⟩ := assembly u origin hit
    let b := (system e).base (0:Fin 56)
    have atBase : origin ∈ (models e).body b :=
      ⟨vertex 0 0,(simplex 0).point_mem (validSimplex 0) 0,root_vertex 0⟩
    have offSide : origin ∉ (models e).side 0 b := by
      rintro ⟨y,hy,he⟩
      change y = origin at he
      have h : vertex 0 0 ∈ (simplex 0).panel 0 := (root_vertex 0).symm ▸ (he ▸ hy)
      exact ((simplex 0).point_on_panel (validSimplex 0) 0 0).mp h rfl
    let P := (models e).panels W
    have eq : P.inc b ⟨origin,atBase⟩ = P.inc (finish u s) ⟨origin,on⟩ := injective rfl
    obtain ⟨w,_,ends,trace⟩ := (W b).exhaustive (models e) (P.same.mp eq).2
    have avoids : 0 ∉ w := fun hw => offSide
      (((models e).trace_iff ((models e).preserves_of_ridges (ridgeMatch e)) b w atBase).mp trace 0 hw)
    refine ⟨_,(owner_finish u s hs).symm.trans ((congrArg owner ends).symm.trans (Root.word_owner e w avoids))⟩
  · rintro ⟨f,rfl⟩
    exact ⟨Root.every_rootCell e f,by
      rw [rootCell,cellHull]
      exact fun l bound => bound _ (seed_zero physical f)⟩

#print axioms Root.owner_eq
#print axioms Root.every_rootCell
#print axioms atOrigin
end Census.OneCap.Coarse
