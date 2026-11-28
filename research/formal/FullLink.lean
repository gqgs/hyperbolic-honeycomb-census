import Tables
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Census
theorem count0 : (fullSolutions p0_0).length = 2 := by decide +kernel
theorem count1 : (fullSolutions p1_0).length = 4 := by decide +kernel
theorem count2 : (fullSolutions p2_0).length = 2 := by decide +kernel
theorem count3 : (fullSolutions p3_0).length = 0 := by decide +kernel
theorem count4 : (fullSolutions p4_0).length = 1 := by decide +kernel
theorem count5 : (fullSolutions p5_0).length = 1 := by decide +kernel
/-- Exactly the two archived endpoint involutions occur, even before congruence. -/
theorem oneCapEndpointSet :
    let es := (fullSolutions p0_0).filterMap (assembled p0_0)
    es.contains 5636949591603150163732019103408050691848532774804549749331115953714920558443357587538844112833140052492214050633952488962243583403122125064871329923584 && es.contains 5636949591603150163732019103408050713436258827021065145520946165271404389174063143916954502936702707920680823846237193116320118867399674710860887491072 = true := by decide +kernel
#print axioms count0
#print axioms count1
#print axioms count2
#print axioms count3
#print axioms count4
#print axioms count5
#print axioms oneCapEndpointSet
#print axioms selectionExhaustive
end Census
