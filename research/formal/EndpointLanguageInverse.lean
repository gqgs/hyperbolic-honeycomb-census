import EndpointLanguageRebase
import UniversalPhysicalFlagEquiv
import GeometricFacetRank

/-! Ambient motions matching coarse tilings transport the intrinsic rank
moves. Intertwining the reached flags with these physical moves therefore
recovers their entire finite-state flag-type language. -/
namespace Census.EndpointLanguage
open Geometry Geometry.Recovery RegisterGauge RegisterMarks UniversalSite UniversalCell EndpointRegister EndpointContinuation FlagDevelopment.Models

noncomputable def physicalRank (X : Tiling) (r : Fin 4) (f : Geometry.Flag X.val) : Geometry.Flag X.val :=
  if r=0 then Edge.next f else if r=3 then FacetRank.next (X:=X) f else reorder (reordering r) f

theorem physicalRank_motion {X Y : Tiling} (g : Motion) (m : maps g X.val Y.val)
    (r : Fin 4) (f : Geometry.Flag X.val) :
    physicalRank Y r (mapsFlag g m f) = mapsFlag g m (physicalRank X r f) := by
  by_cases zero : r=0
  · simpa only [physicalRank,zero,if_pos] using Edge.equivariant g m f
  by_cases three : r=3
  · simpa only [physicalRank,zero,three,if_false,if_pos] using FacetRank.equivariant (X:=X) (Y:=Y) g m f
  · simpa only [physicalRank,zero,three,if_false] using (mapped_reorder g m (reordering r) f).symm

variable {p p' : Problem} {e e' : Nat} (hp : p∈suppliedTables) (a : Accepted p e)
    (ht : p'∈suppliedTables) (b : Accepted p' e') {q : Fin p.n} {q' : Fin p'.n}

def Intertwines (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}
    (elig : Eligible (family hp a q)) : Prop := ∀ (u : (system hp a).Lift q) (r : Fin 4),
  physicalFlag hp a ((system hp a).rank q r u) = physicalRank ⟨family hp a q,elig⟩ r (physicalFlag hp a u)

theorem language_of_motion (A : Eligible (family hp a q)) (B : Eligible (family ht b q'))
    (ca : Intertwines hp a A) (cb : Intertwines ht b B)
    (g : Motion) (m : maps g (family hp a q) (family ht b q')) :
    ∃ i j, Same a b i j := by
  let X : Tiling := ⟨_,A⟩
  let Y : Tiling := ⟨_,B⟩
  have matched (u : (system hp a).Lift q) (v : (system ht b).Lift q')
      (h : mapsFlag g m (physicalFlag hp a u)=physicalFlag ht b v) :
      Same a b u.val.1 v.val.1 := by
    intro w
    induction w generalizing u v with
    | nil =>
      exact type_of_marked_motion hp a ht b u v g (fun i => congrArg (fun f => f.neighbor i) h)
    | cons r w ih =>
      apply ih ((system hp a).rank q r u) ((system ht b).rank q' r v)
      rw [ca,cb,←physicalRank_motion (X:=X) (Y:=Y) g m r _,h]
  let u := (system hp a).base q
  obtain ⟨v,same⟩ := physicalFlag_surjective ht b (mapsFlag g m (physicalFlag hp a u))
  exact ⟨u.val.1,v.val.1,matched u v same.symm⟩

#print axioms physicalRank_motion
#print axioms language_of_motion
end Census.EndpointLanguage
