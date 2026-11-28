import Tables
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Census
theorem oppositeSubgroup1 : (fullSolutions p3_1).length = 0 := by decide +kernel
#print axioms oppositeSubgroup1
end Census
