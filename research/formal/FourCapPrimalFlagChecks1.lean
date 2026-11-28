import FourCapPrimalFlagDefs
namespace Census.FourCapPrimal
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000
theorem imageBlock3 : block imageTest 3 = true := by decide +kernel
theorem imageBlock4 : block imageTest 4 = true := by decide +kernel
theorem imageBlock5 : block imageTest 5 = true := by decide +kernel
theorem rankBlock3 : block rankTest 3 = true := by decide +kernel
theorem rankBlock4 : block rankTest 4 = true := by decide +kernel
theorem rankBlock5 : block rankTest 5 = true := by decide +kernel
end Census.FourCapPrimal
