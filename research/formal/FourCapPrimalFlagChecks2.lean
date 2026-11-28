import FourCapPrimalFlagDefs
namespace Census.FourCapPrimal
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000
theorem imageBlock6 : block imageTest 6 = true := by decide +kernel
theorem imageBlock7 : block imageTest 7 = true := by decide +kernel
theorem imageBlock8 : block imageTest 8 = true := by decide +kernel
theorem rankBlock6 : block rankTest 6 = true := by decide +kernel
theorem rankBlock7 : block rankTest 7 = true := by decide +kernel
theorem rankBlock8 : block rankTest 8 = true := by decide +kernel
end Census.FourCapPrimal
