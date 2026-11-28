import UniversalSiteCorners
import RegisterMarkedFaces

namespace Census.UniversalSite
open Geometry Set RegisterGauge RegisterMarks EndpointRegister EndpointContinuation FlagDevelopment.Models SiteSolids
variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}

theorem ranked_corner_mem (u : (system hp a).Lift q) (k : Fin 4) :
    (ranked hp a).corner u k ∈ (models hp a).body u :=
  ⟨_, (ranked hp a).proto _ ▸ ((ranked hp a).shape _).point_mem ((ranked hp a).valid _) k, rfl⟩

theorem ranked_corner_off (u : (system hp a).Lift q) (k : Fin 4) :
    (ranked hp a).corner u k ∉ (models hp a).side k u := by
  rintro ⟨z,hz,he⟩
  have eq := ((models hp a).act u.val.2).injective he
  subst z
  exact (((ranked hp a).shape _).point_on_panel ((ranked hp a).valid _) k k).mp
    ((ranked hp a).facet k _ ▸ hz) rfl

/-- Every flag containing a developed corner is in the corresponding residue. -/
theorem at_corner (dev : Develops hp a q) (u v : (system hp a).Lift q) (k : Fin 4)
    (inside : (ranked hp a).corner u k ∈ (models hp a).body v) :
    v ∈ restricted u {r | r ≠ k} := by
  obtain ⟨windows,h,develop,_,_⟩ := dev
  let M := models hp a
  let P := M.panels windows
  let z := (ranked hp a).corner u k
  have hz : z ∈ M.body u := ranked_corner_mem hp a u k
  have eq : P.inc u ⟨z,hz⟩ = P.inc v ⟨z,inside⟩ := by
    apply h.injective
    exact (develop (P.inc u ⟨z,hz⟩)).trans (develop (P.inc v ⟨z,inside⟩)).symm
  obtain ⟨w,_,ends,path⟩ := (windows u).exhaustive M (P.same.mp eq).2
  have crossed := (M.trace_iff (M.preserves_of_ridges (ridgeMatch hp a)) u w hz).mp path
  refine ⟨w,?_,ends⟩
  rintro r hr rfl
  exact ranked_corner_off hp a u r (crossed r hr)

theorem residue_iff_corner (dev : Develops hp a q) (u v : (system hp a).Lift q) (k : Fin 4) :
    v ∈ restricted u {r | r ≠ k} ↔ (ranked hp a).corner v k = (ranked hp a).corner u k := by
  constructor
  · rintro ⟨w,ok,rfl⟩
    exact (ranked hp a).held_corner u w k (fun h => ok k h rfl)
  · intro h
    exact at_corner hp a dev u v k (h ▸ ranked_corner_mem hp a v k)

/-- A coarse solid is determined by its developed rank-three corner. -/
theorem owner_iff_center (dev : Develops hp a q) (u v : (system hp a).Lift q) :
    owner hp a u = owner hp a v ↔ (ranked hp a).corner u 3 = (ranked hp a).corner v 3 := by
  constructor
  · intro same
    let z := (ranked hp a).corner u 3
    have here : z ∈ owner hp a v := same ▸ inside hp a u (ranked_corner_mem hp a u 3)
    obtain ⟨w,ok,hz⟩ := assemble_owner hp a v here
    have toU := (residue_iff_corner hp a dev u (finish v w) 3).mp (at_corner hp a dev u _ 3 hz)
    exact toU.symm.trans ((ranked hp a).held_corner v w 3 (fun h => ok 3 h rfl))
  · intro same
    obtain ⟨w,ok,rfl⟩ := (residue_iff_corner hp a dev u v 3).mpr same.symm
    exact (hold_word hp a u w ok).symm

#print axioms at_corner
#print axioms owner_iff_center
end Census.UniversalSite
