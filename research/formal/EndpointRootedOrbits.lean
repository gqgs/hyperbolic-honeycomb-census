import EndpointGeometricCongruence
import GeometricFlagParity

/-! A rooted language equality is exactly an ambient congruence taking
one prescribed physical flag to the other. The named states need not be
distinct modulo that language. -/
namespace Census.EndpointLanguage
open Geometry Geometry.Recovery Geometry.Recovery.Machine RegisterGauge RegisterMarks
open UniversalSite UniversalCell EndpointRegister EndpointContinuation FlagDevelopment.Models
variable {p p' : Problem} {e e' : Nat} {q : Fin p.n} {q' : Fin p'.n}
variable (hp : p∈suppliedTables) (a : Accepted p e) (ht : p'∈suppliedTables) (b : Accepted p' e')

private theorem flag_ext {X : Family} {f h : Geometry.Flag X} (k : f.kind=h.kind) (c : f.cell=h.cell)
    (x : f.x=h.x) (n : ∀ i, f.neighbor i=h.neighbor i) : f=h := by
  have := funext n
  cases f; cases h; congr

/-- The relative world frame carries the two *specified* flags and their
entire families. No global injectivity of the named language is needed. -/
theorem rooted_motion (u : (system hp a).Lift q) (v : (system ht b).Lift q')
    (same : Same a b u.val.1 v.val.1) :
    ∃ (g : Motion) (m : maps g (family hp a q) (family ht b q')),
      mapsFlag g m (physicalFlag hp a u)=physicalFlag ht b v := by
  let U := (models hp a).motion u.val.2
  let V := (models ht b).motion v.val.2
  let g := U.inv.then V
  have mU : maps U.inv (family hp a q) (family hp a u.val.1) := maps_inv (rebase hp a u)
  rw [(realizes_same hp a ht b same).1] at mU
  have m := maps_then mU (rebase ht b v)
  refine ⟨g,m,?_⟩
  have point (x : Point) : g.toEquiv (u.val.2.val x)=v.val.2.val x := by
    change v.val.2.val (u.val.2.val.symm (u.val.2.val x))=v.val.2.val x
    rw [Equiv.symm_apply_apply]
  have image (S : Set Point) : g.toEquiv '' (u.val.2.val '' S)=v.val.2.val '' S := by
    rw [Set.image_image]
    exact congrArg (fun f : Point→Point => f '' S) (funext point)
  have tags : stateType u.val.1=stateType v.val.1 := same []
  apply flag_ext
  · exact congrArg tagKind tags
  · change g.toEquiv '' (u.val.2.val '' OneCap.Physical.markedCell (representative (stateType u.val.1)))=_
    rw [image,tags]
    rfl
  · exact point origin
  · intro i
    change g.toEquiv (u.val.2.val (localNeighbor (stateType u.val.1) i))=v.val.2.val (localNeighbor _ i)
    rw [point,tags]

theorem rooted_iff (da : Develops hp a q) (ea : Eligible (family hp a q))
    (db : Develops ht b q') (eb : Eligible (family ht b q'))
    (u : (system hp a).Lift q) (v : (system ht b).Lift q') :
    Same a b u.val.1 v.val.1 ↔
      ∃ (g : Motion) (m : maps g (family hp a q) (family ht b q')),
        mapsFlag g m (physicalFlag hp a u)=physicalFlag ht b v := by
  refine ⟨rooted_motion hp a ht b u v,?_⟩
  rintro ⟨g,m,h⟩ w
  let X : Tiling := ⟨_,ea⟩
  let Y : Tiling := ⟨_,eb⟩
  induction w generalizing u v with
  | nil =>
    exact type_of_marked_motion hp a ht b u v g (fun i => congrArg (fun f => f.neighbor i) h)
  | cons r w ih =>
    apply ih ((system hp a).rank q r u) ((system ht b).rank q' r v)
    rw [intrinsic_moves hp a da ea,intrinsic_moves ht b db eb,←physicalRank_motion (X:=X) (Y:=Y),h]

def rootedRelation (a : Accepted p e) : Setoid (Fin p.n) where
  r := Same a a
  iseqv := ⟨fun _ _ => rfl,fun h w => (h w).symm,fun h k w => (h w).trans (k w)⟩

theorem rooted_class_iff (dev : Develops hp a q) (elig : Eligible (family hp a q))
    (u v : (system hp a).Lift q) :
    Same a a u.val.1 v.val.1 ↔
      project (X:=⟨_,elig⟩) (physicalFlag hp a u)=project (X:=⟨_,elig⟩) (physicalFlag hp a v) := by
  rw [rooted_iff hp a hp a dev elig dev elig]
  constructor
  · rintro ⟨g,m,h⟩
    apply Quotient.sound
    refine ⟨g,m,?_,?_,?_,?_⟩
    · have k := congrArg Geometry.Flag.kind h
      exact k
    · exact congrArg Geometry.Flag.cell h
    · exact congrArg Geometry.Flag.x h
    · exact fun i => congrArg (fun f => f.neighbor i) h
  · intro h
    obtain ⟨g,m,k,c,x,n⟩ := @Quotient.exact _ (flagOrbits _) _ _ h
    exact ⟨g,m,flag_ext k c x n⟩

#print axioms rooted_motion
#print axioms rooted_iff
#print axioms rooted_class_iff
end Census.EndpointLanguage
