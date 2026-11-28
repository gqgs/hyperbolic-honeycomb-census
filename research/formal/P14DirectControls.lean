import P14Direct3x411x275

namespace Census.P14DirectControls
open P14Direct3x411x275 DirectGeometry

private def rootChange (change : Node → Node) : DirectTreeUpper.Data :=
  {d with node := fun j => if j=363 then change (tree j) else tree j}

theorem rejects_wrong_mass :
    DirectTreeUpper.ok p1_4 (rootChange (fun v => {v with total:=65})) 363=false := by decide +kernel

theorem rejects_missing_branch :
    DirectTreeUpper.ok p1_4 (rootChange (fun v => {v with edges:=v.edges.drop 1})) 363=false := by decide +kernel

theorem rejects_undetermined_terminal :
    DirectTreeUpper.ok p1_4 (rootChange (fun _ => ⟨0,1,30,[]⟩)) 363=false := by decide +kernel

#print axioms rejects_wrong_mass
#print axioms rejects_missing_branch
#print axioms rejects_undetermined_terminal
end Census.P14DirectControls
