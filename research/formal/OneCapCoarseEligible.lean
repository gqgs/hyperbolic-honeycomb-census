import OneCapCoarseFaces

/-! The global-to-local transfer for the actual one-cap solids. Once the
canonical origin star has been identified, every geometric incidence and
every coarse intersection is decided in one of its 56 known cells. -/
namespace Census.OneCap.Coarse
open Geometry Set OneCap.Physical SiteSolids FlagDevelopment.Models EndpointContinuation

private theorem contains_corner {k : Kind} {A : Cell} {x : Point} (h : corner k A x) : x ∈ A := by
  obtain ⟨g,rfl,y,hy,rfl⟩ := h
  exact ⟨_,seedSolid hy,rfl⟩

private theorem origin_corner (f : Fin 56) : corner (setup0.kind f) (rootCell f) origin := by
  obtain ⟨y,hy,eq⟩ := seed_zero physical f
  exact ⟨_,rfl,y,hy,eq⟩

/-- Intrinsic diameter endpoints identify the type of a geometric corner;
the canonical cell indexing contributes exactly the specified 8/24/24. -/
private theorem inventoryCount (k : Kind) : Fintype.card {i : Fin 56 // setup0.kind i=k} = inventory k := by
  cases k <;> decide +kernel

noncomputable def incident_action {X : Family} {g : Motion} (h : maps g X X) (x : Point) (k : Kind) :
    {c : Cell // c ∈ X ∧ corner k c x} ≃ {c : Cell // c ∈ X ∧ corner k c (g.toEquiv x)} where
  toFun c := ⟨g.toEquiv '' c.val,(h _).mp c.property.1,corner_transport c.property.2⟩
  invFun c := ⟨g.inv.toEquiv '' c.val,((maps_inv h) _).mp c.property.1,by
    simpa only [Motion.inv,Equiv.symm_apply_apply] using corner_transport (g:=g.inv) c.property.2⟩
  left_inv c := Subtype.ext (by simp [Motion.inv])
  right_inv c := Subtype.ext (by simp [Motion.inv])

def OriginStar (e : Fin 2) : Prop := ∀ A : Cell, A ∈ family e 0 ∧ origin ∈ A ↔ ∃ f : Fin 56, A=rootCell f

theorem incidences {e : Fin 2} (assembled : Assembles e 0) (star : OriginStar e)
    {x : Point} (hx : site (family e 0) x) (k : Kind) :
    Nonempty ({A : Cell // A ∈ family e 0 ∧ corner k A x} ≃ Fin (inventory k)) := by
  classical
  obtain ⟨g,rfl⟩ := site_orbit e assembled hx
  let f (i : {i : Fin 56 // setup0.kind i=k}) :
      {A : Cell // A ∈ family e 0 ∧ corner k A origin} :=
    ⟨rootCell i.val,((star _).mpr ⟨_,rfl⟩).1,by simpa only [i.property] using origin_corner i.val⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      exact Subtype.ext (cells_distinct physical SiteFan.cert0 (congrArg Subtype.val eq))
    · intro A
      obtain ⟨j,hj⟩ := (star _).mp ⟨A.property.1,contains_corner A.property.2⟩
      have cor : corner k (rootCell j) origin := hj ▸ A.property.2
      have ki := ((intrinsicCorners (show modelCopy (rootCell j) (setup0.kind j) (motion physical j) from rfl) k origin).mp cor).1
      exact ⟨⟨j,ki.symm⟩,Subtype.ext hj.symm⟩
  exact ⟨(incident_action (return_maps g) origin k).symm.trans
    ((Equiv.ofBijective f bij).symm.trans ((Fintype.equivFin _).trans (finCongr (inventoryCount k))))⟩

theorem face_to_face {e : Fin 2} (assembled : Assembles e 0) (star : OriginStar e)
    (W : ∀ u : (system e).Lift 0, (models e).Window u) (inj : Function.Injective ((models e).panels W).develop)
    (rootFaces : ∀ i j : Fin 56, i ≠ j → face (rootCell i) (rootCell i ∩ rootCell j))
    (A : Cell) (ha : A ∈ family e 0) (B : Cell) (hb : B ∈ family e 0) (different : A ≠ B) :
    A ∩ B = ∅ ∨ face A (A ∩ B) ∧ face B (A ∩ B) := by
  rcases (A ∩ B).eq_empty_or_nonempty with no | hit
  · exact Or.inl no
  right
  obtain ⟨u,k,l,ca,cb⟩ := shared_corner W inj assembled A B ha hb hit
  obtain ⟨g,eq⟩ := site_orbit e assembled ⟨A,ha,k,ca⟩
  have repr (U : Cell) (hu : U ∈ family e 0) (mem : u.val.2.val origin ∈ U) :
      ∃ i : Fin 56, g.val.val '' rootCell i = U := by
    have at0 : origin ∈ g.val.val.symm '' U := ⟨_,eq ▸ mem,g.val.val.symm_apply_apply _⟩
    have inFam : g.val.val.symm '' U ∈ family e 0 := (return_maps g⁻¹ _).mp hu
    obtain ⟨i,h⟩ := (star _).mp ⟨inFam,at0⟩
    exact ⟨i,by rw [← h,Equiv.image_symm_image]⟩
  obtain ⟨i,rfl⟩ := repr A ha (contains_corner ca)
  obtain ⟨j,rfl⟩ := repr B hb (contains_corner cb)
  have ne : i ≠ j := fun h => different (congrArg (fun i => g.val.val '' rootCell i) h)
  constructor
  · simpa only [Set.image_inter g.val.val.injective] using return_faces g (rootFaces i j ne)
  · simpa only [Set.image_inter g.val.val.injective,Set.inter_comm (g.val.val '' rootCell j)] using
      return_faces g (rootFaces j i ne.symm)

theorem eligible_of_root (e : Fin 2) (assembled : Assembles e 0) (star : OriginStar e)
    (W : ∀ u : (system e).Lift 0, (models e).Window u) (inj : Function.Injective ((models e).panels W).develop)
    (lf : LocallyFinite (fun u : (system e).Lift 0 => (models e).body u))
    (cover : ∀ x : Point, ∃ u : (system e).Lift 0, x ∈ (models e).body u)
    (rootFaces : ∀ i j : Fin 56, i ≠ j → face (rootCell i) (rootCell i ∩ rootCell j)) :
    Eligible (family e 0) where
  models := models_family
  covers := covers_family cover
  faceToFace := face_to_face assembled star W inj rootFaces
  locallyFinite := bounded_family assembled lf
  incidence := fun _ hx => incidences assembled star hx
  vertexTransitive := fun _ hx _ hy => vertex_transitive e assembled hx hy

#print axioms eligible_of_root
end Census.OneCap.Coarse
