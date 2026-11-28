import P14DirectResidualRow
import P14DirectQuantities
import AnchorCount
namespace Census.P14DirectQuantities
open TrivialMask

theorem full_after_two : (fullSolutions p1_4).length =
    (99+27) + (((row21.erase 234).erase 342).map (fun i => count p1_4 (2^i))).sum :=
  full_after_two_of chart234 P14Direct.chart342

#print axioms full_after_two
end Census.P14DirectQuantities
