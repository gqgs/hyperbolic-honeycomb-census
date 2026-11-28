import GeometricMachineRows

/-! A finite positive spanning certificate for every native model
vertex. A supporting plane through the vertex which contains any
nonneighboring model vertex contains two distinct root edge neighbors. -/
namespace Census.Geometry.Recovery.Machine.ConeData
open Set Edge
def sub (a b : Z3) : Z3 := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def det (a b c : Z3) : Int :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)+a.2.1*(b.2.2*c.1-b.1*c.2.2)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def axis (w : Row) (i : Fin 3) := sub (ray w i) w.root
def orient (w : Row) := det (axis w 0) (axis w 1) (axis w 2)
def weight (w : Row) (s : Z3) (i : Fin 3) : Int :=
  let d := sub s w.root
  let e := orient w
  Fin.cases (e*det d (axis w 1) (axis w 2)) (Fin.cases (e*det (axis w 0) d (axis w 2))
    (fun _ => e*det (axis w 0) (axis w 1) d)) i

def coneTest (k : Kind) (w : Row) := (sites k).all (fun z => decide (
    (∀ i : Fin 3, 0≤weight w z i) ∧ (z=w.root ∨ z∈Edge.around k w.root ∨
      ∃ i j : Fin 3, i≠j ∧ 0<weight w z i ∧ 0<weight w z j)))
theorem cones (k : Kind) : (rows k).all (coneTest k)=true := by cases k <;> decide +kernel

#print axioms cones
end Census.Geometry.Recovery.Machine.ConeData
