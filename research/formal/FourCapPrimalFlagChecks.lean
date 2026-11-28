import FourCapPrimalFlagChecks0
import FourCapPrimalFlagChecks1
import FourCapPrimalFlagChecks2
import FourCapPrimalFlagChecks3
import FourCapPrimalFlagChecks4
import FourCapPrimalFlagChecks5
import FourCapPrimalFlagChecks6
namespace Census.FourCapPrimal
theorem imageCert : ∀ a, imageTest a = true := by
  apply full
  intro b; fin_cases b
  · exact imageBlock0
  · exact imageBlock1
  · exact imageBlock2
  · exact imageBlock3
  · exact imageBlock4
  · exact imageBlock5
  · exact imageBlock6
  · exact imageBlock7
  · exact imageBlock8
  · exact imageBlock9
  · exact imageBlock10
  · exact imageBlock11
  · exact imageBlock12
  · exact imageBlock13
  · exact imageBlock14
  · exact imageBlock15
  · exact imageBlock16
  · exact imageBlock17
  · exact imageBlock18
  · exact imageBlock19
  · exact imageBlock20

theorem rankCert : ∀ a, rankTest a = true := by
  apply full
  intro b; fin_cases b
  · exact rankBlock0
  · exact rankBlock1
  · exact rankBlock2
  · exact rankBlock3
  · exact rankBlock4
  · exact rankBlock5
  · exact rankBlock6
  · exact rankBlock7
  · exact rankBlock8
  · exact rankBlock9
  · exact rankBlock10
  · exact rankBlock11
  · exact rankBlock12
  · exact rankBlock13
  · exact rankBlock14
  · exact rankBlock15
  · exact rankBlock16
  · exact rankBlock17
  · exact rankBlock18
  · exact rankBlock19
  · exact rankBlock20
#print axioms imageCert
#print axioms rankCert
end Census.FourCapPrimal
