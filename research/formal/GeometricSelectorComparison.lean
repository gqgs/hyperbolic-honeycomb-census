import GeometricGalleryCongruence
import GeometricMachinePacking
import EndpointRootedQuotient
import EndpointClassification

namespace Census.Geometry.Recovery.Gallery
open Machine RegisterGauge UniversalCell EndpointRegister EndpointClassification

noncomputable def index {X : Tiling} (f : Flag X.val) : Fin (size X) := numbering X (project f)

theorem index_onto (X : Tiling) : Function.Surjective (index (X:=X)) := by
  intro j
  obtain ⟨f,hf⟩ := Quotient.exists_rep ((numbering X).symm j)
  exact ⟨f,(congrArg (numbering X) hf).trans ((numbering X).apply_symm_apply j)⟩

private theorem observes (X : Tiling) (o : Problem) (q : State X) :
    RegisterGauge.stateType (p:=recovered X o) (numbering X q)=typeAt q := by
  apply Fin.ext
  change slot (recovered X o).tags (numbering X q) % 7=_
  rw [read_tag,Nat.mod_eq_of_lt (namedType X _).isLt]
  simp only [namedType,Equiv.symm_apply_apply]

private theorem follows {X : Tiling} (o : Problem) (f : Flag X.val) (w : List (Fin 4)) :
    run (packed_accepted X o).rank (index f) w=index (run (move (X:=X)) f w) := by
  induction w generalizing f with
  | nil => rfl
  | cons r w ih =>
    change run _ ((packed_accepted X o).rank r (numbering X (project f))) w=_
    rw [rank_conjugacy,projects]
    exact ih (move r f)

theorem intrinsic_same {X Y : Tiling} (o v : Problem) (f : Flag X.val) (h : Flag Y.val) :
    EndpointLanguage.Same (packed_accepted X o) (packed_accepted Y v) (index f) (index h) ↔ Same f h := by
  have obs {Z : Tiling} (z : Problem) (t : Flag Z.val) (w : List (Fin 4)) :
      stateType (run (packed_accepted Z z).rank (index t) w)=flagType (run (move (X:=Z)) t w) := by
    rw [follows]
    exact observes Z z (project _)
  exact ⟨fun a w => (obs o f w).symm.trans ((a w).trans (obs v h w)),
    fun a w => (obs o f w).trans ((a w).trans (obs v h w).symm)⟩

theorem intrinsic_root_test {X Y : Tiling} (o v : Problem) (f : Flag X.val) (h : Flag Y.val) :
    EndpointLanguage.sameRoot (packed_accepted X o) (packed_accepted Y v) (index f) (index h)=true ↔
      ∃ g : Motion, maps g X.val Y.val ∧ MarkedCell.Match g f h := by
  rw [EndpointLanguage.sameRoot_iff,intrinsic_same,rooted_iff]

private theorem some_root {p t : Problem} {e u : Nat} (a : Accepted p e) (b : Accepted t u) (i : Fin p.n) :
    EndpointLanguage.compareRoots a b i=true ↔ ∃ j, EndpointLanguage.Same a b i j := by
  simp [EndpointLanguage.compareRoots,List.any_eq_true,EndpointLanguage.sameRoot_iff]

theorem intrinsic_test {X Y : Tiling} (o v : Problem) (f : Flag X.val) :
    EndpointLanguage.compareRoots (packed_accepted X o) (packed_accepted Y v) (index f)=true ↔
      ambient.r X Y := by
  rw [some_root]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨h,rfl⟩ := index_onto Y j
    obtain ⟨g,m,_⟩ := (rooted_iff f h).mp ((intrinsic_same o v f h).mp hj)
    exact ⟨g,m⟩
  · rintro ⟨g,m⟩
    exact ⟨index (mapsFlag g m f),(intrinsic_same _ _ _ _).mpr (motion_same g m f)⟩

private noncomputable def namedIndex (s : Presentation) (j : Fin s.table.n) : Fin (size s.realized) :=
  numbering s.realized (EndpointLanguage.namedClass s.supplied s.accepted s.global.2 j)

private theorem index_surj (s : Presentation) : Function.Surjective (namedIndex s) :=
  (numbering s.realized).surjective.comp (EndpointLanguage.namedClass_onto _ _ s.global.1 s.global.2)

private theorem named_obs (s : Presentation) (o : Problem) (j : Fin s.table.n) :
    stateType (p:=recovered s.realized o) (namedIndex s j)=stateType j :=
  (observes _ _ _).trans (EndpointLanguage.orbitEquiv_type s.supplied s.accepted s.global.1 s.global.2
    (Quotient.mk _ j))

private theorem named_run (s : Presentation) (o : Problem) (j : Fin s.table.n) (w : List (Fin 4)) :
    run (packed_accepted s.realized o).rank (namedIndex s j) w=namedIndex s (run s.accepted.rank j w) := by
  induction w generalizing j with
  | nil => rfl
  | cons r w ih =>
    change run _ ((packed_accepted s.realized o).rank r (numbering s.realized _)) w=_
    have step : rank s.realized r (EndpointLanguage.namedClass s.supplied s.accepted s.global.2 j)=
        EndpointLanguage.namedClass s.supplied s.accepted s.global.2 (s.accepted.rank r j) :=
      (EndpointLanguage.namedClass_rank s.supplied s.accepted s.global.1 s.global.2 r j).symm
    rw [rank_conjugacy,step]
    exact ih _

/-- The finite comparison against the original selector, with its original
state labels, decides whether it represents a given eligible tiling once
the intrinsic finite orbit machine of that tiling is supplied. -/
theorem selector_test {X : Tiling} (o : Problem) (f : Flag X.val) (s : Presentation) :
    EndpointLanguage.compareRoots (packed_accepted X o) s.accepted (index f)=true ↔ ambient.r X s.realized := by
  rw [← intrinsic_test o o f,some_root,some_root]
  have eq (j : Fin s.table.n) : EndpointLanguage.Same (packed_accepted X o) s.accepted (index f) j ↔
      EndpointLanguage.Same (packed_accepted X o) (packed_accepted s.realized o) (index f) (namedIndex s j) := by
    have obs (w : List (Fin 4)) : stateType (run (packed_accepted s.realized o).rank (namedIndex s j) w)=
        stateType (run s.accepted.rank j w) := by rw [named_run,named_obs]
    exact ⟨fun a w => (a w).trans (obs w).symm,fun a w => (a w).trans (obs w)⟩
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,(eq j).mp hj⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,rfl⟩ := index_surj s k
    exact ⟨j,(eq j).mpr hk⟩

/-- Geometric recovery is equivalent to hitting an original selector in
the finite rank-and-tag comparison for each intrinsic orbit machine. -/
theorem recovery_iff (o : Problem) : Function.Surjective Presentation.classOf ↔
    ∀ (X : Tiling) (f : Flag X.val), ∃ s : Presentation,
      EndpointLanguage.compareRoots (packed_accepted X o) s.accepted (index f)=true := by
  constructor
  · intro onto X f
    obtain ⟨s,hit⟩ := onto (Quotient.mk ambient X)
    exact ⟨s,(selector_test o f s).mpr (ambient.symm (Quotient.exact hit))⟩
  · intro all q
    induction q using Quotient.inductionOn with
    | _ X =>
      obtain ⟨c,hc,_⟩ := X.property.covers origin
      obtain ⟨f,_⟩ := flag_at_cell X ⟨c,hc⟩
      obtain ⟨s,hit⟩ := all X f
      exact ⟨s,Quotient.sound (ambient.symm ((selector_test o f s).mp hit))⟩

#print axioms intrinsic_root_test
#print axioms intrinsic_test
#print axioms selector_test
#print axioms recovery_iff
end Census.Geometry.Recovery.Gallery
