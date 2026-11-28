import FourCapPrimalFlagDefs
namespace Census.FourCapPrimal
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000
theorem imageBlock12 : block imageTest 12 = true := by decide +kernel
theorem imageBlock13 : block imageTest 13 = true := by decide +kernel
theorem imageBlock14 : block imageTest 14 = true := by decide +kernel
theorem rankBlock12 : block rankTest 12 = true := by decide +kernel
theorem rankBlock13 : block rankTest 13 = true := by decide +kernel
theorem rankBlock14 : block rankTest 14 = true := by decide +kernel
end Census.FourCapPrimal
