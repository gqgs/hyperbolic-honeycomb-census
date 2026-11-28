import P05Chart1Cases
import P05Chart1Exclusion
namespace Census.P05Chart1
open P05Chart3 (N)
set_option exponentiation.threshold 2048
theorem decomposition : N [1] = N [2] + N [3] + N [1,347,351,49,95,389] + 3*N [1,347,351,51] :=
  decomposition_of_zero P05C3Rup.P05Chart1Exclusion.zero1x347x351x50
#print axioms decomposition
end Census.P05Chart1
