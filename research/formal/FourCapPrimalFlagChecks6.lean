import FourCapPrimalFlagDefs
namespace Census.FourCapPrimal
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000
theorem imageBlock18 : block imageTest 18 = true := by decide +kernel
theorem imageBlock19 : block imageTest 19 = true := by decide +kernel
theorem imageBlock20 : block imageTest 20 = true := by decide +kernel
theorem rankBlock18 : block rankTest 18 = true := by decide +kernel
theorem rankBlock19 : block rankTest 19 = true := by decide +kernel
theorem rankBlock20 : block rankTest 20 = true := by decide +kernel
end Census.FourCapPrimal
