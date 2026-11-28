import OneCapCoarseAssembly
import ChamberNearestKlein

namespace Census.OneCap.Coarse
open Geometry Set FlagDevelopment.Models EndpointContinuation SiteSolids Projective
open OneCap.Physical

variable {e : Fin 2} {q : Fin 56}

def family (e : Fin 2) (q : Fin 56) : Family := range (owner (e:=e) (q:=q))

noncomputable def placementOf (u : (system e).Lift q) : Motion :=
  (motion physical (Physical.owner u.val.1)).then ((models e).motion u.val.2)

theorem owner_copy (u : (system e).Lift q) : modelCopy (owner u) (kind u.val.1) (placementOf u) := by
  change u.val.2.val '' ((motion physical _).toEquiv '' solid _) = _
  rw [image_image]
  rfl

theorem models_family (c : Cell) (hc : c ∈ family e q) : ∃ k g, modelCopy c k g := by
  obtain ⟨u,rfl⟩ := hc
  exact ⟨_,_,owner_copy u⟩

def Assembles (e : Fin 2) (q : Fin 56) := ∀ (u : (system e).Lift q) (x : Point), x ∈ owner u →
  ∃ w : List (Fin 4), (∀ r ∈ w, r ≠ 3) ∧ x ∈ (models e).body (finish u w)

theorem covers_family (cover : ∀ x, ∃ u : (system e).Lift q, x ∈ (models e).body u) (x : Point) :
    ∃ C ∈ family e q, x ∈ C := by
  obtain ⟨u,hu⟩ := cover x
  exact ⟨_,⟨u,rfl⟩,inside u hu⟩

/-- The finite flag cover of each owner converts local finiteness of the
developed tetrahedra to bounded-ball local finiteness of the model cells. -/
theorem bounded_family (assembly : Assembles e q) (lf : LocallyFinite (fun u : (system e).Lift q => (models e).body u))
    (R : ℝ) : {c | c ∈ family e q ∧ ∃ x ∈ c, coshSq origin x ≤ R}.Finite := by
  have lf' := lf.finite_nonempty_inter_compact (ChamberNearest.Klein.compactCoshSublevel origin R)
  refine (lf'.image owner).subset ?_
  rintro C ⟨⟨u,rfl⟩,x,hx,dist⟩
  obtain ⟨w,hw,inBody⟩ := assembly u x hx
  exact ⟨finish u w,⟨x,inBody,dist⟩,owner_finish u w hw⟩

def sitesAt (u : (system e).Lift q) (j : Fin 4) : Set Point := u.val.2.val '' subSites u.val.1 j

private theorem sites_at_step (u : (system e).Lift q) (j r : Fin 4) (hr : j ≠ r) :
    sitesAt ((system e).rank q r u) j = sitesAt u j := by
  change (u.val.2 * (system e).shift r u.val.1).val '' subSites (next e u.val.1 r) j = _
  unfold sitesAt
  rw [← move_sets e u.val.1 r j hr,image_image]
  rfl

theorem sites_at_finish (u : (system e).Lift q) (j : Fin 4) (w : List (Fin 4)) (hw : j ∉ w) :
    sitesAt (finish u w) j = sitesAt u j := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih =>
    exact (ih _ (fun ht => hw (List.mem_cons_of_mem _ ht))).trans
      (sites_at_step u j r (fun he => hw (List.mem_cons.mpr (Or.inl he))))

private theorem anchor_native (p : Fin 56) (j : Fin 4) : origin ∈ subSites p j := by
  rw [selected_points]
  refine ⟨seed_zero physical _,?_⟩
  rw [affineLinear]
  change _*0+_*0+_*0+0=0
  ring

theorem anchored (u : (system e).Lift q) (j : Fin 4) :
    u.val.2.val origin ∈ sitesAt u j := ⟨_,anchor_native _ _,rfl⟩

theorem corner_of_sitesAt (u : (system e).Lift q) {x : Point} (j : Fin 4) (hx : x ∈ sitesAt u j) :
    corner (kind u.val.1) (owner u) x := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨s,hseed,rfl⟩ := subSites_le _ _ hy
  exact ⟨_,owner_copy u,s,hseed,rfl⟩

/-- A gallery through a common point preserves one of the two flags'
geometric faces. That face contains the *starting flag's own site*, which
is therefore a true model corner of both coarse owners. -/
theorem contact_corner (W : ∀ u : (system e).Lift q, (models e).Window u)
    (u v : (system e).Lift q) {x : Point} (hx : x ∈ (models e).contact u v) :
    corner (kind u.val.1) (owner u) (u.val.2.val origin) ∧
    corner (kind v.val.1) (owner v) (u.val.2.val origin) := by
  obtain ⟨j,hj⟩ := (models e).noCommonSide (noCommon e) u x hx.1
  obtain ⟨w,_,ends,path⟩ := (W u).exhaustive (models e) hx
  have missing : j ∉ w := fun hw => hj (((models e).trace_iff ((models e).preserves_of_ridges (ridgeMatch e)) u w hx.1).mp path j hw)
  have eq := sites_at_finish u j w missing
  rw [ends] at eq
  exact ⟨corner_of_sitesAt _ j (anchored u j),corner_of_sitesAt _ j (eq ▸ anchored u j)⟩

/-- Coarse owners meeting at any point have a common model vertex, even
when the two witnessing flags are not neighbors. -/
theorem shared_corner (W : ∀ u : (system e).Lift q, (models e).Window u)
    (injective : Function.Injective ((models e).panels W).develop) (assembly : Assembles e q)
    (A B : Cell) (ha : A ∈ family e q) (hb : B ∈ family e q) (hit : (A ∩ B).Nonempty) :
    ∃ (u : (system e).Lift q) (k l : Kind),
      corner k A (u.val.2.val origin) ∧ corner l B (u.val.2.val origin) := by
  obtain ⟨x,xa,xb⟩ := hit
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨w,hw,wa⟩ := assembly a x xa
  obtain ⟨s,hs,sb⟩ := assembly b x xb
  let u := finish a w
  let v := finish b s
  let P := (models e).panels W
  have same : P.inc u ⟨x,wa⟩ = P.inc v ⟨x,sb⟩ := injective rfl
  have h := contact_corner W u v (P.same.mp same).2
  exact ⟨u,_,_,(owner_finish a w hw) ▸ h.1,(owner_finish b s hs) ▸ h.2⟩

#print axioms bounded_family
#print axioms shared_corner
end Census.OneCap.Coarse
