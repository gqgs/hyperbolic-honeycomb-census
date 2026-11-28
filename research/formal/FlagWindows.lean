import FlagAssembly
namespace Census.FlagDevelopment.Models
open Set Geometry EndpointContinuation
variable {Q R G : Type*} [Group G] {A : System Q R G} (M : FlagDevelopment.Models A) {q : Q}

/-- A finite set of words with a closure test *on the geometric intersection*
for every next rank. The returning word may depend on the point of that
intersection. A word is a sequence of actual facet crossings. -/
structure Window (u : A.Lift q) where
  words : Finset (List R)
  start : [] ∈ words
  next : ∀ w ∈ words, ∀ r z, z ∈ M.trace u w → z ∈ M.side r (finish u w) →
    ∃ v ∈ words, finish u v = A.rank q r (finish u w) ∧ z ∈ M.trace u v

theorem Window.exhaustive {u v : A.Lift q} (W : M.Window u) {z : Point}
    (h : z ∈ M.contact u v) : ∃ w ∈ W.words, finish u w=v ∧ z ∈ M.trace u w := by
  obtain ⟨hu,path⟩ := h
  induction path with
  | refl => exact ⟨[],W.start,rfl,hu⟩
  | tail _ edge ih =>
    obtain ⟨w,hw,rfl,hit⟩ := ih
    obtain ⟨r,rfl,on⟩ := edge
    exact W.next w hw r z hit on

theorem Window.contact_eq {u : A.Lift q} (W : M.Window u) (v : A.Lift q) :
    M.contact u v = ⋃ w : {w // w ∈ W.words ∧ finish u w=v}, M.trace u w.val := by
  ext z; constructor
  · intro h
    obtain ⟨w,hw,e,hit⟩ := W.exhaustive M h
    exact mem_iUnion.mpr ⟨⟨w,hw,e⟩,hit⟩
  · intro h
    obtain ⟨w,hit⟩ := mem_iUnion.mp h
    exact w.property.2 ▸ M.traceSound u w.val hit

theorem Window.closed {u : A.Lift q} (W : M.Window u) (v : A.Lift q) : IsClosed (M.contact u v) := by
  rw [W.contact_eq M v]
  let J := {w : List R // w ∈ W.words ∧ finish u w=v}
  letI : Finite J := Finite.of_injective (fun w : J => (⟨w.val,w.property.1⟩ : ↥W.words))
    (fun _ _ e => Subtype.ext (congrArg (fun t : ↥W.words => t.val) e))
  exact isClosed_iUnion_of_finite (fun w : J => M.closedTrace u w.val)

theorem Window.finiteNeighbors {u : A.Lift q} (W : M.Window u) : {v | (M.contact u v).Nonempty}.Finite := by
  apply (W.words.finite_toSet.image (finish u)).subset
  rintro v ⟨z,hz⟩
  obtain ⟨w,hw,e,_⟩ := W.exhaustive M hz
  exact ⟨w,hw,e⟩

def panels (windows : ∀ u : A.Lift q, M.Window u) : PanelDevelopment.Panels (A.Lift q) where
  body := M.body
  compact := M.compactBody
  contact := M.contact
  closed i j := (windows i).closed M j
  inside h := ⟨h.1,M.contactEnd h⟩
  refl _ _ h := ⟨h,.refl⟩
  symm := M.symmetricContact
  trans a b := ⟨a.1,a.2.trans b.2⟩
  finiteNeighbors i := (windows i).finiteNeighbors M

#print axioms Window.exhaustive
#print axioms panels
end Census.FlagDevelopment.Models
