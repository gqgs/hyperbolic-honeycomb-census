import FourCapPrimalFlagDefs
namespace Census.FourCapPrimal
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000
theorem imageBlock9 : block imageTest 9 = true := by decide +kernel
theorem imageBlock10 : block imageTest 10 = true := by decide +kernel
theorem imageBlock11 : block imageTest 11 = true := by decide +kernel
theorem rankBlock9 : block rankTest 9 = true := by decide +kernel
theorem rankBlock10 : block rankTest 10 = true := by decide +kernel
theorem rankBlock11 : block rankTest 11 = true := by decide +kernel
end Census.FourCapPrimal
