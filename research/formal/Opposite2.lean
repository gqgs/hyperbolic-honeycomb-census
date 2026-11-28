import Tables
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Census
theorem oppositeSubgroup2 : (fullSolutions p3_2).length = 0 := by decide +kernel
#print axioms oppositeSubgroup2
end Census
