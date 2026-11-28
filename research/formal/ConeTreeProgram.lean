import VertexConeCover
/-! A bounded, first-order certificate for an exact subdivision of three-space.
Each successful execution reconstructs a proof tree. Fuel bounds the verifier,
including when its input contains cycles or out-of-range references. -/
namespace Census.ConeTreeProgram
open VertexConeCover

structure Program (J : Type*) where
  tag : Nat → Nat
  owner : Nat → J
  left : Nat → Nat
  right : Nat → Nat
  a : Nat → Int
  b : Nat → Int
  g : Nat → Int
  middle : Nat → Ray

def atLeaf {J : Type*} (n : J → Fin 3 → Ray) (j : J) (u v w : Ray) := decide (
  ∀ k, 0 ≤ dotI (n j k) u ∧ 0 ≤ dotI (n j k) v ∧ 0 ≤ dotI (n j k) w)

def cutOK {J : Type*} (P : Program J) (k : Nat) (u v : Ray) := decide (
  0 < P.a k ∧ 0 < P.b k ∧ 0 < P.g k ∧
  ∀ h : Fin 3, between (P.a k) (P.b k) u v h = P.g k * P.middle k h)

def run {J : Type*} (P : Program J) (n : J → Fin 3 → Ray) :
    Nat → Nat → Ray → Ray → Ray → Bool
  | 0,_,_,_,_ => false
  | t+1,k,u,v,w =>
    if P.tag k=0 then atLeaf n (P.owner k) u v w
    else if P.tag k=1 then run P n t (P.left k) v w u
    else cutOK P k u v && run P n t (P.left k) u (P.middle k) w &&
      run P n t (P.right k) (P.middle k) v w

theorem sound {J : Type*} (P : Program J) (n : J → Fin 3 → Ray)
    (t k : Nat) (u v w : Ray) (good : run P n t k u v w = true) : Tree n u v w := by
  induction t generalizing k u v w with
  | zero => contradiction
  | succ t ih =>
    simp only [run] at good
    split at good
    · exact .leaf _ (of_decide_eq_true good)
    split at good
    · exact .rotate (ih _ _ _ _ good)
    obtain ⟨⟨cut,left⟩,right⟩ := (by simpa only [Bool.and_eq_true] using good :
      (cutOK P k u v = true ∧ run P n t (P.left k) u (P.middle k) w = true) ∧ _)
    obtain ⟨ha,hb,hg,he⟩ := of_decide_eq_true cut
    exact .splitTo _ _ _ ha hb hg (funext he) (ih _ _ _ _ left) (ih _ _ _ _ right)

structure Packed where
  sizePred : Nat
  endpoint : Fin 2
  rank : Fin 4
  offset : Nat
  nodes : Array Nat
  cuts : Array (Array Int)
  roots : Array Nat
  fuel : Nat
deriving Inhabited

def bits (x p : Nat) : Nat := (x >>> p) % 65536
def three (a b c : Int) (i : Fin 3) := if i=0 then a else if i=1 then b else c
def Packed.code (P : Packed) (k : Nat) := P.nodes[k]!
def Packed.aux (P : Packed) (k : Nat) := bits (P.code k) 2
def Packed.cut (P : Packed) (k : Nat) (j : Nat) := (P.cuts[P.aux k]!)[j]!
def Packed.program (P : Packed) : Program (Fin (P.sizePred+1)) where
  tag k := P.code k % 4
  owner k := Fin.ofNat _ (P.aux k)
  left k := bits (P.code k) 18
  right k := bits (P.code k) 34
  a k := P.cut k 0
  b k := P.cut k 1
  g k := P.cut k 2
  middle k := three (P.cut k 3) (P.cut k 4) (P.cut k 5)

def signNumber (a b c : Bool) := (if a then 4 else 0)+(if b then 2 else 0)+(if c then 1 else 0)
def Packed.pass (P : Packed) (n : Fin (P.sizePred+1) → Fin 3 → Ray) (a b c : Bool) :=
  run P.program n P.fuel P.roots[signNumber a b c]! (axis 0 a) (axis 1 b) (axis 2 c)
theorem Packed.covers (P : Packed) (n : Fin (P.sizePred+1) → Fin 3 → Ray)
    (pass : ∀ a b c, P.pass n a b c = true) : Octants n := by
  intro s
  exact sound P.program n _ _ _ _ _ (pass (s 0) (s 1) (s 2))

theorem relabelNormals {J H K : Type*} {src : J → H → Ray} {dst : J → K → Ray}
    (eq : ∀ j k, ∃ h, dst j k = src j h) {u v w : Ray} (t : Tree src u v w) : Tree dst u v w := by
  induction t with
  | leaf j good =>
    apply Tree.leaf j
    intro k
    obtain ⟨h,he⟩ := eq j k
    rw [he]
    exact good h
  | split a b ha hb _ _ ih ih' => exact .split a b ha hb ih ih'
  | splitTo a b g ha hb hg he _ _ ih ih' => exact .splitTo a b g ha hb hg he ih ih'
  | rotate _ ih => exact .rotate ih

theorem relabelOwners {I J H K : Type*} {src : I → H → Ray} {dst : J → K → Ray} (f : I → J)
    (eq : ∀ i k, ∃ h, dst (f i) k = src i h) {u v w : Ray} (t : Tree src u v w) : Tree dst u v w := by
  induction t with
  | leaf i good =>
    apply Tree.leaf (f i)
    intro k
    obtain ⟨h,he⟩ := eq i k
    rw [he]
    exact good h
  | split a b ha hb _ _ ih ih' => exact .split a b ha hb ih ih'
  | splitTo a b g ha hb hg he _ _ ih ih' => exact .splitTo a b g ha hb hg he ih ih'
  | rotate _ ih => exact .rotate ih

#print axioms sound
end Census.ConeTreeProgram
