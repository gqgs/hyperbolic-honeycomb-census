import LocalLinkSymCheck

namespace Census.LocalLinkTables
def activeIds (c : Case) (m : Nat) := (List.range (order c)).filter m.testBit
def closedMask (c : Case) (m : Nat) := m.testBit 0 && (activeIds c m).all (fun i =>
  m.testBit (inverseIndex c i) && (activeIds c m).all (fun j => m.testBit (productIndex c i j)))
def recognize (c : Case) (m : Nat) := !(closedMask c m) || (subsets c).contains m
def conjugateIndex (c : Case) (g i : Nat) := productIndex c (productIndex c g i) (inverseIndex c g)
def listTest (c : Case) := (List.range (subsets c).length).all fun j =>
  let m := (subsets c)[j]!
  let r := slot (repWord c) j
  let g := slot (conjWord c) j
  decide (m < 2^(order c)) && closedMask c m && decide (r < (subsets c).length) &&
    decide (g < order c) && (List.range (order c)).all (fun i =>
      m.testBit i == ((subsets c)[r]!).testBit (conjugateIndex c g i))
end Census.LocalLinkTables
