import EndpointLanguageGeometry

namespace Census.EndpointContinuation.System
variable {Q R G : Type*} [Group G] (A : System Q R G)

/-- A flag reached from q identifies the whole component based at its
state with the q-component by left multiplication by its actual frame. -/
def fromReached {q : Q} (u : A.Lift q) : A.Lift u.val.1 ≃ A.Lift q where
  toFun v := ⟨left u.val.2 v.val,u.property.trans (by simpa [left] using A.walk_left u.val.2 v.property)⟩
  invFun v := ⟨left u.val.2⁻¹ v.val,by
    have h := A.walk_left u.val.2⁻¹ ((A.walk_back u.property).trans v.property)
    simpa [left] using h⟩
  left_inv v := Subtype.ext (by simp [left])
  right_inv v := Subtype.ext (by simp [left])

end Census.EndpointContinuation.System

namespace Census.EndpointLanguage
open Geometry Set RegisterGauge RegisterMarks UniversalSite UniversalCell EndpointRegister EndpointContinuation FlagDevelopment.Models
variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)

private theorem end_state {q : Fin p.n} (u : (system hp a).Lift q) (w : List (Fin 4)) :
    (finish u w).val.1=run a.rank u.val.1 w := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih => exact ih _

theorem rebase {q : Fin p.n} (u : (system hp a).Lift q) :
    maps ((models hp a).motion u.val.2) (family hp a u.val.1) (family hp a q) := by
  let F := (system hp a).fromReached u
  have image (v : (system hp a).Lift u.val.1) :
      owner hp a (F v) = ((models hp a).motion u.val.2).toEquiv '' owner hp a v := by
    change (u.val.2*v.val.2).val '' OneCap.Physical.markedCell _ =
      u.val.2.val '' (v.val.2.val '' OneCap.Physical.markedCell _)
    rw [image_image]
    rfl
  intro C
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨F v,image v⟩
  · rintro ⟨v,h⟩
    obtain ⟨t,rfl⟩ := F.surjective v
    exact ⟨t,Set.image_injective.mpr u.val.2.val.injective ((image t).symm.trans h)⟩

/-- All state choices on one original endpoint give ambient-congruent
unmarked coarse model families. An actual reached frame is the motion. -/
theorem bases (q q' : Fin p.n) : ∃ g : Motion, maps g (family hp a q') (family hp a q) := by
  obtain ⟨w,_,hw⟩ := UniversalSite.connected hp a q q'
  let u := finish ((system hp a).base q) w
  have eq : u.val.1=q' := (end_state hp a _ w).trans hw
  exact ⟨_,eq ▸ rebase hp a u⟩

/-- For unrooted equivalence the matching roots may be chosen anywhere.
The finite-state presentations and their specified base states can differ. -/
theorem unrooted {p' : Problem} {e' : Nat} (ht : p'∈suppliedTables)
    (b : Accepted p' e') (q : Fin p.n) (q' : Fin p'.n)
    (agreement : ∃ i j, Same a b i j) :
    ∃ g : Motion, maps g (family hp a q) (family ht b q') := by
  obtain ⟨i,j,same⟩ := agreement
  obtain ⟨f,first⟩ := bases hp a i q
  obtain ⟨g,last⟩ := bases ht b q' j
  have eq := (realizes_same hp a ht b same).1
  exact ⟨f.then g,maps_then (eq ▸ first) last⟩

#print axioms bases
#print axioms unrooted
end Census.EndpointLanguage
