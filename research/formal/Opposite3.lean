import Tables
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Census
theorem oppositeSubgroup3 : (fullSolutions p3_3).length = 0 := by decide +kernel
#print axioms oppositeSubgroup3
end Census
