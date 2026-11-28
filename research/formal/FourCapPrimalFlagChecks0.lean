import FourCapPrimalFlagDefs
namespace Census.FourCapPrimal
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000
theorem imageBlock0 : block imageTest 0 = true := by decide +kernel
theorem imageBlock1 : block imageTest 1 = true := by decide +kernel
theorem imageBlock2 : block imageTest 2 = true := by decide +kernel
theorem rankBlock0 : block rankTest 0 = true := by decide +kernel
theorem rankBlock1 : block rankTest 1 = true := by decide +kernel
theorem rankBlock2 : block rankTest 2 = true := by decide +kernel
end Census.FourCapPrimal
