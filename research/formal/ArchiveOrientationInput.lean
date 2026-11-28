import TrivialMaskUnordered

/-! All masks and polygon gauges below refer to the original option numbering. -/
namespace Census.ArchiveOrientationInput
abbrev Word := List (Fin 4)
def step (p : Problem) (e : Nat) (r : Fin 4) (x : Nat) :=
  slot (match r.val with | 0 => e | 1 => p.s₁ | 2 => p.s₂ | _ => p.s₃) x
def reach (p : Problem) (e x : Nat) (w : Word) := w.foldl (fun i r => step p e r i) x
def obs (p : Problem) (e x : Nat) (w : Word) := slot p.tags (reach p e x w) % 7

structure Header where
  colors : Nat
  bad : Nat
  witness : Nat
  tests : List Word
  anchors : List Nat

def fixed (p : Problem) (h : Header) := (List.range p.n).all fun x =>
  ([1,2,3] : List (Fin 4)).all fun r => h.colors.testBit (step p 0 r x) != h.colors.testBit x

def localCandidates (p : Problem) (h : Header) :=
  (List.range p.n).all fun x => h.colors.testBit x == h.colors.testBit 0 ||
    (h.tests.any fun w => obs p 0 x w != obs p 0 0 w) || h.anchors.contains x

def badWitness (p : Problem) (h : Header) (i : Nat) : Bool :=
  !h.bad.testBit i || (p.options[i]?).any fun opt =>
    let x := slot h.witness i
    decide (x<p.n) && opt.domain.testBit x &&
      (h.colors.testBit (slot opt.value x) == h.colors.testBit x)

def staticOK (p : Problem) (h : Header) := fixed p h && localCandidates p h &&
  (h.tests.all fun w => !w.contains 0) && (List.range p.options.size).all (badWitness p h)

structure Entry where
  options : List Nat
  words : List Word

def clashes (p : Problem) (e : Nat) : List Nat → List Word → Bool
  | [], [] => true
  | x::xs, w::ws => (obs p e x w != obs p e 0 w) && clashes p e xs ws
  | _,_ => false

def entryOK (p : Problem) (h : Header) (x : Entry) := (assembled p x.options).any fun e =>
  decide x.options.Nodup && ((List.range p.n).all fun i =>
    h.colors.testBit (slot e i) != h.colors.testBit i) && clashes p e h.anchors x.words

def oddWord (p : Problem) (w : Word) :=
  !w.contains 0 && (reach p 0 0 w==0) && w.foldl (fun s _ => !s) false

end Census.ArchiveOrientationInput
