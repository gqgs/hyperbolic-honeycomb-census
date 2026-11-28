import EndpointContinuation
import PanelQuotient

/-! Reachable flags are (abstract state, ordered geometric frame). A panel
crossing at a point must pass through its specified closed facet. -/
namespace Census.FlagDevelopment
open Set Geometry EndpointContinuation
variable {Q R G : Type*} [Group G] (A : System Q R G)

structure Models (A : System Q R G) where
  act : G →* Equiv.Perm Point
  metric : ∀ g x y, coshSq (act g x) (act g y) = coshSq x y
  proto : Q → Set Point
  compact : ∀ q, IsCompact (proto q)
  connected : ∀ q, IsPreconnected (proto q)
  facet : R → Q → Set Point
  closedFacet : ∀ r q, IsClosed (facet r q)
  inside : ∀ r q, facet r q ⊆ proto q
  nonempty : ∀ r q, (facet r q).Nonempty
  facetMatch : ∀ r q, act (A.shift r q) '' facet r (A.next r q) = facet r q

namespace Models
variable {A} (M : Models A) {q : Q}
def motion (g : G) : Motion := ⟨M.act g,M.metric g⟩
noncomputable def homeo (g : G) : Point ≃ₜ Point := ⟨M.act g,(M.motion g).continuous,(M.motion g).inv.continuous⟩
def body (u : A.Lift q) := M.act u.val.2 '' M.proto u.val.1
def side (r : R) (u : A.Lift q) := M.act u.val.2 '' M.facet r u.val.1
theorem compactBody (u : A.Lift q) : IsCompact (M.body u) :=
  (M.compact _).image (M.motion _).continuous
theorem connectedBody (u : A.Lift q) : IsPreconnected (M.body u) :=
  (M.connected _).image _ (M.motion _).continuous.continuousOn
theorem closedSide (r : R) (u : A.Lift q) : IsClosed (M.side r u) :=
  (M.homeo _).isClosedMap _ (M.closedFacet r _)
theorem sideInside (r : R) (u : A.Lift q) : M.side r u ⊆ M.body u := image_mono (M.inside r _)
theorem sideNonempty (r : R) (u : A.Lift q) : (M.side r u).Nonempty := (M.nonempty r _).image _
theorem sideMatched (r : R) (u : A.Lift q) : M.side r (A.rank q r u) = M.side r u := by
  change M.act (u.val.2*A.shift r u.val.1) '' M.facet r (A.next r u.val.1) = M.act u.val.2 '' M.facet r u.val.1
  rw [← M.facetMatch r u.val.1,image_image,map_mul]; rfl

def Cross (x : Point) (u v : A.Lift q) := ∃ r, A.rank q r u = v ∧ x ∈ M.side r u
theorem symmetricCross (x : Point) : Symmetric (M.Cross (q:=q) x) := by
  rintro a _ ⟨r,rfl,h⟩
  exact ⟨r,A.rank_back q r a,M.sideMatched r a ▸ h⟩

/-- Contacts distinguish different local sheets, even at equal developed
coordinates. Only a gallery of identifications at the point counts. -/
def contact (u v : A.Lift q) := {x | x ∈ M.body u ∧ Relation.ReflTransGen (M.Cross x) u v}

theorem contactEnd {u v : A.Lift q} {z : Point} (h : z ∈ M.contact u v) : z ∈ M.body v := by
  obtain ⟨start,path⟩ := h
  induction path with
  | refl => exact start
  | tail _ edge _ =>
    obtain ⟨r,rfl,side⟩ := edge
    apply M.sideInside r
    rwa [M.sideMatched]

theorem symmetricContact {u v : A.Lift q} {z : Point} (h : z ∈ M.contact u v) :
    z ∈ M.contact v u :=
  ⟨M.contactEnd h,Relation.ReflTransGen.symmetric (M.symmetricCross z) h.2⟩

theorem moveBody (g : A.returns q) (u : A.Lift q) :
    M.body (A.reindex q g u) = M.act g.val '' M.body u := by
  simp only [body,A.reindex_frame,A.reindex_state,map_mul,image_image]; rfl
theorem moveSide (g : A.returns q) (r : R) (u : A.Lift q) :
    M.side r (A.reindex q g u) = M.act g.val '' M.side r u := by
  simp only [side,A.reindex_frame,A.reindex_state,map_mul,image_image]; rfl
theorem moveCross (g : A.returns q) {u v : A.Lift q} {z : Point} (h : M.Cross z u v) :
    M.Cross (M.act g.val z) (A.reindex q g u) (A.reindex q g v) := by
  obtain ⟨r,rfl,side⟩ := h
  exact ⟨r,(A.reindex_rank q g r u).symm,M.moveSide g r u ▸ mem_image_of_mem _ side⟩
theorem moveContact (g : A.returns q) {u v : A.Lift q} {z : Point} (h : z ∈ M.contact u v) :
    M.act g.val z ∈ M.contact (A.reindex q g u) (A.reindex q g v) := by
  refine ⟨M.moveBody g u ▸ mem_image_of_mem _ h.1,?_⟩
  exact h.2.lift (A.reindex q g) (fun _ _ => M.moveCross g)

def finish (u : A.Lift q) : List R → A.Lift q
  | [] => u
  | r :: w => finish (A.rank q r u) w
def trace (u : A.Lift q) : List R → Set Point
  | [] => M.body u
  | r :: w => M.side r u ∩ trace (A.rank q r u) w

theorem closedTrace (u : A.Lift q) (w : List R) : IsClosed (M.trace u w) := by
  induction w generalizing u with
  | nil => exact (M.compactBody u).isClosed
  | cons r w ih => exact (M.closedSide r u).inter (ih _)

theorem traceSound (u : A.Lift q) (w : List R) : M.trace u w ⊆ M.contact u (finish u w) := by
  induction w generalizing u with
  | nil => exact fun _ h => ⟨h,.refl⟩
  | cons r w ih =>
    intro z hz
    obtain ⟨side,later⟩ := hz
    exact ⟨M.sideInside r u side,(Relation.ReflTransGen.single (show M.Cross z u (A.rank q r u)
      from ⟨r,rfl,side⟩)).trans ((ih _ later).2)⟩

#print axioms moveContact
#print axioms traceSound
end Models
end Census.FlagDevelopment
