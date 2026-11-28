import LinkData
import LocalFanStatic
import Mathlib.Data.List.Sort

namespace Census.Geometry.Recovery.SiteSphere.ArchiveLink
open Census.LocalFanTrace
abbrev Z := Metric.Z
abbrev Mat := Z × Z × Z
def vertices (c : Fin 6) : Array Links.V := ![Links.vs0,Links.vs1,Links.vs2,Links.vs3,Links.vs4,Links.vs5] c
def faces (c : Fin 6) : List Links.Face := ![Links.fs0,Links.fs1,Links.fs2,Links.fs3,Links.fs4,Links.fs5] c
def sourcePoint (c : Fin 6) (i : Nat) (s : Fin 3) : Z :=
  let f := (faces c)[i]!
  (vertices c)[(![f.i,f.j,f.k] s)]!

def ix (x : Z) (j : Fin 3) : Int := ![x.1,x.2.1,x.2.2] j
def col (B : Mat) (j : Fin 3) : Z := (ix B.1 j,ix B.2.1 j,ix B.2.2 j)
def orthogonal (B : Mat) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    decide (Metric.dot (col B i) (col B j)=if i=j then 225 else 0)

def placed (B : Mat) (v : Z) : Z := (255*Metric.dot B.1 v,255*Metric.dot B.2.1 v,255*Metric.dot B.2.2 v)
structure Row where
  target : Nat
  source : Nat
  first : Fin 3
  second : Fin 3
  third : Fin 3
def Row.perm (r : Row) (s : Fin 3) := ![r.first,r.second,r.third] s
structure Witness where
  cls : Fin 6
  B : Mat
  rows : List Row

def rowTest (d : Data) (p : Nat→Z) (w : Witness) (r : Row) : Bool :=
  decide (r.source<(faces w.cls).length ∧ r.first≠r.second ∧ r.first≠r.third ∧ r.second≠r.third) &&
    (List.finRange 3).all (fun s => decide (p (Metric.slot (d.face r.target) s)=placed w.B (sourcePoint w.cls r.source (r.perm s))))

def test (d : Data) (p : Nat→Z) (n mask : Nat) (w : Witness) : Bool :=
  orthogonal w.B && decide (w.rows.map Row.target=(List.range n).filter mask.testBit) &&
  ((List.range (faces w.cls).length).all fun i => (w.rows.map Row.source).contains i) &&
  w.rows.all (rowTest d p w)
end Census.Geometry.Recovery.SiteSphere.ArchiveLink
