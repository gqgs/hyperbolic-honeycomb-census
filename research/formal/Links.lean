import Std
namespace Census.Links
abbrev V := Int × Int × Int
def dot (a b : V) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
structure Face where
  i : Nat
  j : Nat
  k : Nat
  normal : V
  height : Int
deriving Inhabited
def corners (f : Face) := [f.i,f.j,f.k]
def support (pts : Array V) (f : Face) := f.i < f.j && f.j < f.k && f.k < pts.size &&
  0 < f.height && (List.range pts.size).all (fun t =>
    let d := dot f.normal pts[t]!
    if (corners f).contains t then d == f.height else d < f.height)
def kind (pts : Array V) (f : Face) : Nat :=
  let v := pts[f.i]!
  let w := pts[f.j]!
  let z := pts[f.k]!
  let ds := [dot v w,dot w z,dot z v]
  if ds.count 72 == 3 then 0
  else if ds.count 54 == 2 && ds.count 72 == 1 then 1
  else if ds.count 54 == 2 && ds.count 63 == 1 then 2
  else 3
def edges (f : Face) : List (Nat × Nat) := [(f.i,f.j),(f.i,f.k),(f.j,f.k)]
def incidence (fs : List Face) : Bool :=
  let es := fs.flatMap edges
  let keys := es.eraseDups
  keys.length == 84 && keys.all fun e => es.count e == 2
def sphere (pts : Array V) := pts.size == 30 && pts.toList.eraseDups.length == 30 &&
  pts.toList.all (fun v => dot v v == 81)
def inventory (pts : Array V) (fs : List Face) : Bool :=
  let kinds := fs.map (kind pts)
  fs.length == 56 && kinds.count 0 == 8 && kinds.count 1 == 24 && kinds.count 2 == 24
end Census.Links
