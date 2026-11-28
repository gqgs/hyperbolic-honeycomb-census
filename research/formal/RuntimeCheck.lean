import RuntimeData

namespace Census

/-- This executable cross-check decodes the archive and checks every chosen endpoint.
Its exit status is a computational check in addition to the named kernel theorems. -/
def runArchive : IO Unit := do
  let mut counts := Array.replicate 6 (0 : Nat)
  let mut chiral := Array.replicate 6 (0 : Nat)
  for (c,p,masks) in archive do
    let mut last : Option Nat := none
    for m in masks do
      if m ≥ 2^p.options.size || last.any (· ≥ m) then
        throw (IO.userError "option mask out of range or repeated")
      last := some m
      let ids := (List.range p.options.size).filter (fun i => m.testBit i)
      let some endpoint := assembled p ids | throw (IO.userError "incomplete side assembly")
      unless validEnd p endpoint do throw (IO.userError "invalid endpoint")
      counts := counts.modify c (· + 1)
      if markedChiral p endpoint then chiral := chiral.modify c (· + 1)
  if counts != #[3053,3744,3443,0,1,1] || chiral != #[104,144,122,0,0,0] then
    throw (IO.userError s!"unexpected totals {counts} {chiral}")
  IO.println s!"Lean executable validated {counts} endpoint records and {chiral} orientation splittings."
end Census

def main : IO Unit := Census.runArchive
