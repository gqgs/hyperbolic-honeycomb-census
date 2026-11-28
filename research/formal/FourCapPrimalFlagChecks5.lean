import FourCapPrimalFlagDefs
namespace Census.FourCapPrimal
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000
theorem imageBlock15 : block imageTest 15 = true := by decide +kernel
theorem imageBlock16 : block imageTest 16 = true := by decide +kernel
theorem imageBlock17 : block imageTest 17 = true := by decide +kernel
theorem rankBlock15 : block rankTest 15 = true := by decide +kernel
theorem rankBlock16 : block rankTest 16 = true := by decide +kernel
theorem rankBlock17 : block rankTest 17 = true := by decide +kernel
end Census.FourCapPrimal
