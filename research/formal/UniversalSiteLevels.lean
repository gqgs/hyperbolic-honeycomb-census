import UniversalSiteAssembly
import RegisterMarkedFaces
import OneCapCoarseFaces

/-! Shared ranked corners identify the complete corresponding coarse
face. For a corner of rank r, any same-point gallery between its two
flags avoids r; all its steps therefore transport the whole face. -/
namespace Census.UniversalSite
open Geometry Set RegisterGauge RegisterMarks EndpointRegister EndpointContinuation
open FlagDevelopment.Models Projective OneCap.Physical
variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}

def level (u : (system hp a).Lift q) (r : Fin 4) : Cell :=
  u.val.2.val '' rankedFace (representative (stateType u.val.1)) r

theorem top_level (u : (system hp a).Lift q) : level hp a u 3=owner hp a u := by
  unfold level owner; rw [full_face]

private theorem placed_exposed (u : (system hp a).Lift q) {C F : Cell} (h : face C F) :
    face (u.val.2.val '' C) (u.val.2.val '' F) := by
  let preserves (i : (system hp a).Lift q) := ∀ A B : Cell, face A B → face (i.val.2.val '' A) (i.val.2.val '' B)
  have all : preserves u := by
    induction (system hp a).reached_by_ranks q u with
    | refl =>
      intro A B ok
      change face (id '' A) (id '' B)
      simpa only [image_id] using ok
    | @tail i j _ edge ih =>
      obtain ⟨r,rfl⟩ := edge
      intro A B ok
      have out := ih _ _ (OneCap.Coarse.placed_face (placement_valid (key a r i.val.1)) ok)
      simp only [image_image] at out
      exact out
  exact all _ _ h

theorem level_face (u : (system hp a).Lift q) (r : Fin 4) (ne : r≠3) :
    face (owner hp a u) (level hp a u r) := by
  have rr : r.val<3 := by have := r.isLt; have : r.val≠3 := fun h => ne (Fin.ext h); omega
  exact placed_exposed hp a u (proper_face (representative (stateType u.val.1)) ⟨r.val,rr⟩)

theorem level_step (u : (system hp a).Lift q) {r s : Fin 4} (ne : r≠s) :
    level hp a ((system hp a).rank q s u) r=level hp a u r := by
  change (u.val.2*((system hp a).shift s u.val.1)).val '' rankedFace _ r = u.val.2.val '' rankedFace _ r
  rw [← face_match hp a u.val.1 s r ne,image_image]
  rfl

theorem level_walk (u : (system hp a).Lift q) (w : List (Fin 4)) (r : Fin 4) (free : r∉w) :
    level hp a (finish u w) r=level hp a u r := by
  induction w generalizing u with
  | nil => rfl
  | cons s w ih =>
    exact (ih ((system hp a).rank q s u) (fun h => free (List.mem_cons_of_mem _ h))).trans
      (level_step hp a u (fun eq => free (eq ▸ List.mem_cons_self)))

theorem corner_level {u v : (system hp a).Lift q} (D : Develops hp a q) (r : Fin 4)
    (eq : (ranked hp a).corner u r=(ranked hp a).corner v r) :
    level hp a u r=level hp a v r := by
  let M := models hp a
  let T := ranked hp a
  obtain ⟨win,h,dev,_,_⟩ := D
  let P := M.panels win
  have member (z : (system hp a).Lift q) : T.corner z r ∈ M.body z :=
    ⟨_,(proto _).point_mem (validProto _) _,rfl⟩
  let x := T.corner u r
  have inU : x∈M.body u := member u
  have inV : x∈M.body v := by change (ranked hp a).corner u r ∈ M.body v; rw [eq]; exact member v
  have contact : x∈M.contact u v := by
    have same : P.inc u ⟨x,inU⟩=P.inc v ⟨x,inV⟩ := h.injective ((dev (P.inc u ⟨x,inU⟩)).trans (dev (P.inc v ⟨x,inV⟩)).symm)
    exact (P.same.mp same).2
  obtain ⟨w,_,endw,trace⟩ := (win u).exhaustive M contact
  have free : r∉w := by
    intro mem
    have on := ((M.trace_iff (M.preserves_of_ridges (ridgeMatch hp a)) u w inU).mp trace) r mem
    obtain ⟨y,faces,pin⟩ := on
    have matchPoint : y=(proto (stateType u.val.1)).point (validProto _) r :=
      (M.act u.val.2).injective pin
    subst y
    exact ((RegisterGauge.proto _).point_on_panel (validProto _) r r).mp faces rfl
  exact (level_walk hp a u w r free).symm.trans (congrArg (fun t => level hp a t r) endw)

private theorem nesting (s : Fin 7) : ∀ (i j : Fin 4), i≤j →
    (chain (representative s) i).all (fun z => (chain (representative s) j).contains z)=true := by
  fin_cases s <;> decide +kernel

theorem lower_corner (u : (system hp a).Lift q) (i j : Fin 4) (le : i≤j) :
    (ranked hp a).corner u i∈level hp a u j := by
  let t := stateType u.val.1
  have inc : subSites (representative t) i ⊆ subSites (representative t) j := by
    rintro _ ⟨z,hz,mem,rfl⟩
    exact ⟨z,hz,List.contains_iff_mem.mp (List.all_eq_true.mp (nesting t i j le) z mem),rfl⟩
  refine ⟨_,?_,rfl⟩
  intro l upper
  exact rank_center_in_hull (representative t) i l (fun y h => upper y (inc h))

theorem level_as_hull (u : (system hp a).Lift q) (j : Fin 4) :
    level hp a u j = hull (u.val.2.val '' subSites (representative (stateType u.val.1)) j) :=
  (ranked hp a).frameHull u _

#print axioms corner_level
#print axioms lower_corner
end Census.UniversalSite
