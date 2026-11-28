import LocalFanTrace
import Mathlib.Data.Fin.VecNotation

namespace Census.LocalFanTrace.Metric
open LocalFanTrace
abbrev Z := Int × Int × Int
abbrev slot (f : Face) (s : Fin 3) : Nat := ![f.a,f.b,f.c] s
abbrev label (f : Face) (s : Fin 3) : Nat := ![f.u,f.v,f.w] s
abbrev rot (s : Fin 3) : Fin 3 := ![1,2,0] s
def dot (a b : Z) : Int := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def vol (a b c : Z) : Int := a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-
  a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def linear (p : Z) := p.1+100000*p.2.1+10000000000*p.2.2
def score (p : Nat→Z) (f : Face) := (linear (p f.a))^3+(linear (p f.b))^3+(linear (p f.c))^3
def scale : Int := 11475

def key (g h k : Int) : Z := (min g h,max g h,k)
def native (j : Fin 5) : Z := ![(8,8,8),(6,8,6),(6,7,6),(6,6,8),(6,6,7)] j
def profiles : List Z := [(8,8,8),(8,6,6),(6,8,6),(6,6,8),(7,6,6),(6,7,6),(6,6,7)]
def times (u : Z) : Z := (u.1*scale^2,u.2.1*scale^2,u.2.2*scale^2)

def corners (p : Nat→Z) (f : Face) (s : Fin 3) : Z :=
  let t := Equiv.swap 0 s
  let z (i : Fin 3) := p (slot f (t i))
  key (dot (z 0) (z 1)) (dot (z 0) (z 2)) (dot (z 1) (z 2))

def checkFace (p : Nat→Z) (decode : Int→Nat) (d : Data) (i : Nat) : Bool :=
  let f := d.face i
  (decode (score p f)==i) && decide (0<vol (p f.a) (p f.b) (p f.c)) &&
  decide (f.shape=(if f.u=0 then 0 else if f.u=1 ∨ f.u=3 then 1 else 2)) &&
  (List.finRange 3).all (fun s => decide (dot (p (slot f s)) (p (slot f s))=9*scale^2) &&
    (List.finRange 5).any (fun j => label f s==j.val && corners p f s==times (native j)))

def starts (f : Face) (s : Fin 3) (a b : Nat) : Bool := slot f s==a && slot f (rot s)==b

def checkWall (p : Nat→Z) (d : Data) (n r : Nat) : Bool :=
  let w := d.wall r
  let g := dot (p w.a) (p w.b)
  decide (w.source<n) && (List.finRange 3).any (fun s => starts (d.face w.source) s w.b w.a) &&
    profiles.all (fun t => g != t.1*scale^2 || w.options.any (fun i => decide (i<n) &&
      (List.finRange 3).any (fun s => let f := d.face i; let c := p (slot f (rot (rot s)))
        starts f s w.a w.b && dot (p w.a) c==t.2.1*scale^2 && dot (p w.b) c==t.2.2*scale^2)))

end Census.LocalFanTrace.Metric
