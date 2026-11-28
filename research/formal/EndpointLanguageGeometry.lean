import UniversalSiteCorners

/-! Equality of entire rooted flag-type languages determines both actual
families in the common seven normalized metric gauges. This implication
allows quotient folds, different state counts, and different subgroups. -/
namespace Census.EndpointLanguage
open Geometry Set RegisterGauge EndpointRegister UniversalSite UniversalCell EndpointContinuation FlagDevelopment.Models
variable {p p' : Problem} {e e' : Nat}

def Same (a : Accepted p e) (b : Accepted p' e') (i : Fin p.n) (j : Fin p'.n) : Prop :=
  ∀ w : List (Fin 4), stateType (run a.rank i w) = stateType (run b.rank j w)

private theorem next {a : Accepted p e} {b : Accepted p' e'} {i j}
    (h : Same a b i j) (r : Fin 4) : Same a b (a.rank r i) (b.rank r j) :=
  fun w => h (r::w)

private theorem step_key {a : Accepted p e} {b : Accepted p' e'} {i j}
    (h : Same a b i j) (r : Fin 4) : key a r i = key b r j := by
  change index (stateType i) r (stateType (a.rank r i)) = index (stateType j) r (stateType (b.rank r j))
  rw [show stateType i=stateType j from h [],show stateType (a.rank r i)=stateType (b.rank r j) from h [r]]

private theorem by_word {Q G : Type*} [Group G] (A : System Q (Fin 4) G)
    {q : Q} (i : A.Lift q) : ∃ w, finish (A.base q) w = i := by
  induction A.reached_by_ranks q i with
  | refl => exact ⟨[],rfl⟩
  | tail _ edge ih =>
    obtain ⟨r,rfl⟩ := edge
    obtain ⟨w,rfl⟩ := ih
    exact ⟨w++[r],finish_append _ _ _⟩

variable (hp : p∈suppliedTables) (a : Accepted p e) (ht : p'∈suppliedTables) (b : Accepted p' e')

private theorem transport {q q'} (u : (system hp a).Lift q) (v : (system ht b).Lift q')
    (same : Same a b u.val.1 v.val.1) (initial : u.val.2=v.val.2) (w : List (Fin 4)) :
    (finish u w).val.2=(finish v w).val.2 ∧
    stateType (finish u w).val.1=stateType (finish v w).val.1 := by
  induction w generalizing u v with
  | nil => exact ⟨initial,same []⟩
  | cons r w ih =>
    apply ih ((system hp a).rank q r u) ((system ht b).rank q' r v) (next same r)
    change u.val.2 * isometry (key a r u.val.1) = v.val.2 * isometry (key b r v.val.1)
    rw [initial,step_key same]

private theorem subset_pair {q q'} (same : Same a b q q') (u : (system hp a).Lift q) :
    ∃ v : (system ht b).Lift q', owner hp a u=owner ht b v ∧
      (models hp a).body u=(models ht b).body v := by
  obtain ⟨w,rfl⟩ := by_word _ u
  let U := finish ((system hp a).base q) w
  let V := finish ((system ht b).base q') w
  have pair := transport hp a ht b ((system hp a).base q) ((system ht b).base q') same rfl w
  change U.val.2=V.val.2 ∧ stateType U.val.1=stateType V.val.1 at pair
  refine ⟨V,?_,?_⟩
  · change U.val.2.val '' OneCap.Physical.markedCell (representative (stateType U.val.1)) =
        V.val.2.val '' OneCap.Physical.markedCell (representative (stateType V.val.1))
    rw [pair.1,pair.2]
  · change U.val.2.val '' (proto (stateType U.val.1)).body = V.val.2.val '' (proto (stateType V.val.1)).body
    rw [pair.1,pair.2]

/-- The two rooted normalized developments have literally identical
model cells and flag tetrahedra throughout the ball. -/
theorem realizes_same {q q'} (same : Same a b q q') :
    family hp a q=family ht b q' ∧ flags hp a q=flags ht b q' := by
  have f := subset_pair hp a ht b same
  have g := subset_pair ht b hp a (show Same b a q' q from fun w => (same w).symm)
  constructor
  · ext C
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,h,_⟩ := f u
      exact ⟨v,h.symm⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,h,_⟩ := g v
      exact ⟨u,h.symm⟩
  · ext C
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,_,h⟩ := f u
      exact ⟨v,h.symm⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,_,h⟩ := g v
      exact ⟨u,h.symm⟩

#print axioms realizes_same
end Census.EndpointLanguage
