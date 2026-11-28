import GeometricPhysicalChartChecks
import EndpointPartition

namespace Census.Geometry.Recovery.PhysicalChart.Options
open Census.LocalLinkTables Census.EndpointPartition
open Census.Geometry.Recovery.PhysicalChart.Raw

def named (c : Case) (q : Flag → Nat) (a : Fin 30) (image : Flag) (x y : Nat) : Prop :=
  ∃ t : Flag, axis c t=a ∧ ((q t=x ∧ q (potential c image t)=y) ∨
    (q t=y ∧ q (potential c image t)=x))

def Collision (rel : Nat → Nat → Prop) := ∃ x y z, rel x y ∧ rel x z ∧ y≠z

def Represents (p : Problem) (i : Nat) (rel : Nat → Nat → Prop) :=
  i<p.options.size ∧ ∀ x y, rel x y ↔ active p x i=true ∧ slot (p.options[i]?.getD default).value x=y

end Census.Geometry.Recovery.PhysicalChart.Options
