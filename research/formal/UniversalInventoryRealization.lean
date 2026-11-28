import UniversalInventoryData
import UniversalSolidDevelopment

/-! All original supplied solutions have the three required incidence counts at
every developed site and hence realize the specified coarse tiling predicate. -/
namespace Census.UniversalSite
open Geometry RegisterGauge RegisterMarks EndpointRegister

private noncomputable def chartLabels : (t : Fin 17) → (library t).omitted = 0 →
    OwnerLabels (RegisterPhysical.physical t).entry
  | ⟨0,_⟩,_ => labels00
  | ⟨1,_⟩,_ => labels01
  | ⟨2,_⟩,_ => labels02
  | ⟨3,_⟩,_ => labels03
  | ⟨4,_⟩,_ => labels04
  | ⟨5,_⟩,h => False.elim ((by decide : (library 5).omitted ≠ 0) h)
  | ⟨6,_⟩,h => False.elim ((by decide : (library 6).omitted ≠ 0) h)
  | ⟨7,_⟩,h => False.elim ((by decide : (library 7).omitted ≠ 0) h)
  | ⟨8,_⟩,h => False.elim ((by decide : (library 8).omitted ≠ 0) h)
  | ⟨9,_⟩,h => False.elim ((by decide : (library 9).omitted ≠ 0) h)
  | ⟨10,_⟩,h => False.elim ((by decide : (library 10).omitted ≠ 0) h)
  | ⟨11,_⟩,h => False.elim ((by decide : (library 11).omitted ≠ 0) h)
  | ⟨12,_⟩,h => False.elim ((by decide : (library 12).omitted ≠ 0) h)
  | ⟨13,_⟩,h => False.elim ((by decide : (library 13).omitted ≠ 0) h)
  | ⟨14,_⟩,h => False.elim ((by decide : (library 14).omitted ≠ 0) h)
  | ⟨15,_⟩,h => False.elim ((by decide : (library 15).omitted ≠ 0) h)
  | ⟨16,_⟩,h => False.elim ((by decide : (library 16).omitted ≠ 0) h)
  | ⟨n+17,h⟩,_ => False.elim (by omega)

private noncomputable def atLabels {p : Problem} {e : Nat} (hp : p∈suppliedTables)
    {a : Accepted p e} {k : Fin 4} {s : Fin p.n} (loc : Located a library k s)
    (labels : OwnerLabels (RegisterPhysical.physical loc.t).entry) :
    OwnerLabels (atLocated hp loc (RegisterPhysical.physical loc.t)).entry := by
  rcases loc with ⟨t,eq,st,i,hit,obs,step⟩
  subst k
  exact labels

theorem inventory_of_chart_library {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)
    (hc : p∈Static.constructiveTables) {q : Fin p.n} (d : Develops hp a q) :
    HasInventory (family hp a q) := by
  intro x hx k
  obtain ⟨u,rfl⟩ := (site_iff hp a x).mp hx
  let loc := (Static.vertex_and_edge hc a u.val.1).some.1
  exact inventory_at_chart hp a d u (atLocated hp loc (RegisterPhysical.physical loc.t))
    (atLabels hp loc (chartLabels loc.t loc.omitted)) k

/-- This forward implication refers to the original selector and the developed
coarse family. It applies at every base state of each selected endpoint. -/
theorem eligible_of_solution {p : Problem} (hp : p∈suppliedTables)
    {ids : List Nat} (good : ids∈fullSolutions p) :
    ∃ e, assembled p ids=some e ∧ ∃ a : Accepted p e, ∀ q : Fin p.n,
      Develops hp a q ∧ FaceToFace hp a q ∧ Eligible (family hp a q) := by
  obtain ⟨e,eq,a,atState⟩ := solid_development_of_solution hp good
  refine ⟨e,eq,a,?_⟩
  intro q
  obtain ⟨dev,faces,criterion⟩ := atState q
  exact ⟨dev,faces,criterion.mpr (inventory_of_chart_library hp a (contributing_of_solution hp good) dev)⟩

#print axioms inventory_of_chart_library
#print axioms eligible_of_solution
end Census.UniversalSite
