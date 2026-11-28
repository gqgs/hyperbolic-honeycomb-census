import OneCapPhysicalModel
import FaceCases.Case0

/-! Supporting intersections for the actual one-cap root placements. -/
namespace Census.OneCap.Coarse
open Geometry Set SiteSolids OneCap.Physical
set_option maxHeartbeats 0

theorem rootCell_faces (f g : Fin 56) (ne : f ≠ g) :
    face (rootCell f) (rootCell f ∩ rootCell g) := by
  have xy (i : Fin 56) : faceTable0.coords setup0 i = true := by
    fin_cases i
    · exact xy0_0
    · exact xy0_1
    · exact xy0_2
    · exact xy0_3
    · exact xy0_4
    · exact xy0_5
    · exact xy0_6
    · exact xy0_7
    · exact xy0_8
    · exact xy0_9
    · exact xy0_10
    · exact xy0_11
    · exact xy0_12
    · exact xy0_13
    · exact xy0_14
    · exact xy0_15
    · exact xy0_16
    · exact xy0_17
    · exact xy0_18
    · exact xy0_19
    · exact xy0_20
    · exact xy0_21
    · exact xy0_22
    · exact xy0_23
    · exact xy0_24
    · exact xy0_25
    · exact xy0_26
    · exact xy0_27
    · exact xy0_28
    · exact xy0_29
    · exact xy0_30
    · exact xy0_31
    · exact xy0_32
    · exact xy0_33
    · exact xy0_34
    · exact xy0_35
    · exact xy0_36
    · exact xy0_37
    · exact xy0_38
    · exact xy0_39
    · exact xy0_40
    · exact xy0_41
    · exact xy0_42
    · exact xy0_43
    · exact xy0_44
    · exact xy0_45
    · exact xy0_46
    · exact xy0_47
    · exact xy0_48
    · exact xy0_49
    · exact xy0_50
    · exact xy0_51
    · exact xy0_52
    · exact xy0_53
    · exact xy0_54
    · exact xy0_55
  have rows (i : Fin 56) : (List.finRange 56).all (faceTable0.agrees setup0.fan i) = true := by
    fin_cases i
    · exact row0_0
    · exact row0_1
    · exact row0_2
    · exact row0_3
    · exact row0_4
    · exact row0_5
    · exact row0_6
    · exact row0_7
    · exact row0_8
    · exact row0_9
    · exact row0_10
    · exact row0_11
    · exact row0_12
    · exact row0_13
    · exact row0_14
    · exact row0_15
    · exact row0_16
    · exact row0_17
    · exact row0_18
    · exact row0_19
    · exact row0_20
    · exact row0_21
    · exact row0_22
    · exact row0_23
    · exact row0_24
    · exact row0_25
    · exact row0_26
    · exact row0_27
    · exact row0_28
    · exact row0_29
    · exact row0_30
    · exact row0_31
    · exact row0_32
    · exact row0_33
    · exact row0_34
    · exact row0_35
    · exact row0_36
    · exact row0_37
    · exact row0_38
    · exact row0_39
    · exact row0_40
    · exact row0_41
    · exact row0_42
    · exact row0_43
    · exact row0_44
    · exact row0_45
    · exact row0_46
    · exact row0_47
    · exact row0_48
    · exact row0_49
    · exact row0_50
    · exact row0_51
    · exact row0_52
    · exact row0_53
    · exact row0_54
    · exact row0_55
  exact completeFace faceTable0 xy (fun i j => List.all_eq_true.mp (rows i) j (List.mem_finRange j))
    physical SiteFan.cert0 f g ne

#print axioms rootCell_faces
end Census.OneCap.Coarse
