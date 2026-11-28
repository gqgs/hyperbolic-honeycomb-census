import P05Chart2DAG

namespace Census.P05Chart2.DAG.Fast
open TrivialChain

/-- Arithmetic decoding of the packed little-endian digits.  No decoding
hypothesis is trusted; the parent rule verifier checks every result. -/
def digits (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => z % 2^width :: digits width n (z / 2^width)

def getKey (z : Nat) : Key := ⟨z/256,z%256⟩

def getWitness (z : Nat) : Witness :=
  ⟨z % 512, digits 10 ((z/262144)%8) (z/2097152), (z/512)%512⟩

def getRule (arity : Nat) (z : Nat) : Rule :=
  let body := z/8
  match z%8 with
  | 0 => .dead body
  | 1 => .clash (body%1024) ((body/1024)%1024) (body/1048576)
  | 2 => .missing (getWitness body)
  | 3 => .close (body%1024) (getWitness (body / 2^(10+arity))) ((body/1024) % 2^arity)
  | 4 => .weaken body
  | 5 => .split (body%32) (digits arity ((body/32)%64) (body/2048))
  | _ => .finish

def field (width word i : Nat) : Nat := (word / 2^(width*i)) % 2^width
end Census.P05Chart2.DAG.Fast
