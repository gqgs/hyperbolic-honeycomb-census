import LocalLinkSubCheck

namespace Census.LocalLinkTables
def conjugacyTest (c : Case) (m n g : Nat) : Bool := (List.range (order c)).all fun i =>
    m.testBit i == n.testBit (conjugateIndex c g i)
def conjugateSome (c : Case) (m n : Nat) : Bool :=
  (List.range (order c)).any (conjugacyTest c m n)
def classTest (c : Case) (j k : Nat) : Bool :=
  (slot (repWord c) j == slot (repWord c) k) ==
  conjugateSome c ((subsets c)[j]!) ((subsets c)[k]!)
end Census.LocalLinkTables
