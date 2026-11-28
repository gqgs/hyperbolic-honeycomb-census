import ArchiveCoverageLanes
import CoverageColumns

namespace Census.CoverageColumns
open ArchiveCoverage TrivialMask TrivialPositive

theorem equivalentBucket {p q c h bucket targets data}
    (positive : Static p q h) (cp : PositiveSearch.clean p=true) (cq : PositiveSearch.clean q=true)
    (checks : ∀ x<p.n, test p q c h bucket targets data x=true) (j : Nat)
    (hit : bucket.testBit j=true) : Equivalent p (mask (ids p c j)) q (mask targets) :=
  equivalent_of_lanes positive cp cq (fun _ member x activeAt =>
    witness (checks x.val x.isLt) hit member activeAt)

#print axioms equivalentBucket
end Census.CoverageColumns
