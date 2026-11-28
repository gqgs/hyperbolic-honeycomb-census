import OneCapCoarseSites

/-! Supporting affine halfspaces are invariant under every reached
projective frame. A normalized inverse matrix gives the transformed
functional even for orientation-reversing edge markings. -/
namespace Census.OneCap.Coarse
open Geometry Set Projective FlagDevelopment.Models EndpointContinuation
open OneCap.Physical

theorem placed_face {P : Placement} (v : P.Valid) {A B : Cell} (faceAB : face A B) :
    face ((P.motion v).toEquiv '' A) ((P.motion v).toEquiv '' B) := by
  obtain ⟨inh,diff,n,b,upper,cut⟩ := faceAB
  let g := (P.motion v).toEquiv
  let l : R4 := four n.x n.y n.z (-b)
  let t := pull P.backward l
  let m := V.mk (t 0) (t 1) (t 2)
  have atSource (x : Point) : linear l (hom x.val) = n.dot x.val - b := by
    simp [affineLinear,l,four,V.dot,sub_eq_add_neg]
  have atTarget (x : Point) :
      n.dot x.val - b = (m.dot (g x).val + t 3) / mv P.backward (hom (g x).val) 3 := by
    have back := linear_act v.backwardSim l (g x)
    change linear l (hom (g.symm (g x)).val) = linear t (hom (g x).val)/_ at back
    rw [Equiv.symm_apply_apply,atSource,affineLinear] at back
    exact back
  refine ⟨inh.image _,(fun he => diff (g.injective.image_injective he)),m,-t 3,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hit := sub_nonpos.mpr (upper x hx)
    rw [atTarget] at hit
    have scaled := (div_le_iff₀ (time_pos v.backwardSim (g x))).mp hit
    linarith
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [cut] at hx
      obtain ⟨inA,sat⟩ := hx
      have zero := (atTarget x).symm.trans (sub_eq_zero.mpr sat)
      have pos := time_pos v.backwardSim (g x)
      have vanishes := (div_eq_zero_iff.mp zero).resolve_right pos.ne'
      exact ⟨⟨_,inA,rfl⟩,by linarith⟩
    · rintro ⟨⟨x,hx,rfl⟩,sat⟩
      refine ⟨x,cut ▸ ⟨hx,?_⟩,rfl⟩
      apply sub_eq_zero.mp
      rw [atTarget]
      have eq : m.dot (g x).val + t 3 = 0 := by linarith
      rw [eq,zero_div]

theorem reached_faces {e : Fin 2} {q : Fin 56} (u : (system e).Lift q)
    {A B : Cell} (h : face A B) : face (u.val.2.val '' A) (u.val.2.val '' B) := by
  let preserves (a : (system e).Lift q) : Prop := ∀ U V : Cell, face U V → face (a.val.2.val '' U) (a.val.2.val '' V)
  have step (a : (system e).Lift q) (r : Fin 4) (ok : preserves a) : preserves ((system e).rank q r a) := by
    intro U V f
    have out := ok _ _ (placed_face (OneCap.validPlacement (index e a.val.1 r)) f)
    simp only [Set.image_image] at out
    exact out
  have all : preserves u := by
    induction (system e).reached_by_ranks q u with
    | refl =>
      intro U V f
      change face (id '' U) (id '' V)
      simpa only [image_id] using f
    | tail _ edge ih =>
      obtain ⟨r,rfl⟩ := edge
      exact step _ r ih
  exact all _ _ h

theorem return_faces {e : Fin 2} {q : Fin 56} (g : (system e).returns q)
    {A B : Cell} (h : face A B) : face (g.val.val '' A) (g.val.val '' B) :=
  reached_faces (e:=e) (q:=q) ⟨(q,g.val),g.property⟩ h

#print axioms return_faces
end Census.OneCap.Coarse
