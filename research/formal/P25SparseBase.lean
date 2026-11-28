import P25SparseCut
import trivial_search_global_schema
import P25ForestSlimP0785Data
import BitRupShared

namespace Census.TrivialForest.P25Sparse
open GlobalCut SparseCut TrivialMask

abbrev lastId := 457854
abbrev packed := P25SharedRup.word RawSlim.P0785.code
def Signed := ∀f, factMatch packed lastId f = true → f.Valid p2_5

structure Grafts : Prop where
  zero : count p2_5 (mask [258])=0
  first : count p2_5 (mask [266,251,1,365,269,259]) ≤ 4
  edge : count p2_5 (mask [267,252,1,365,269,259]) ≤ 636
  main : count p2_5 (mask [252,1,365,269,259]) ≤ 16880

theorem local_bound {n} (D : List Nat) (cut : Region 30 n) (V : Signed)
    (ok : check p25schema P25.word packed lastId D cut=true) (p : Holds (promises p25schema D cut)) :
    count p2_5 (mask D) ≤ n :=
  SparseCut.bound good_p2_5 p25schema P25.word packed lastId V D cut ok p

end Census.TrivialForest.P25Sparse
