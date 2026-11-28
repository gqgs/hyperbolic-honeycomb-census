import OneCapBulkIndex

namespace Census.OneCap.Bulk
abbrev Store := Array (Array Nat)

structure Raw where
  offsets : Store
  lasts : Store
  points : Store
  indices : Store
  factors : Store
  scores : Store
  peaks : Store
  dictionary : Store
  paths : Store
  neighbors : Store
end Census.OneCap.Bulk
