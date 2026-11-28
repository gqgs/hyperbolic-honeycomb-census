import WaterNearest
import FaceCases.Case4
import FullLink
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Census.Waterman
open Geometry Set SiteSolids

def homogeneous (q : Projective.Z4) : H Int := ((q 0,q 1,q 2),q 3)
def waterRow (f : Fin 56) : SphereRow :=
  let n := setup4.fan.normal f
  ⟨(3*n.1,3*n.2.1,3*n.2.2),setup4.fan.height f,
    (faceTable4.row f).map (fun a => homogeneous (faceTable4.key a.2))⟩

theorem checkedRows (f : Fin 56) : (waterRow f).test = true := by
  fin_cases f <;> decide +kernel
theorem waterValid (f : Fin 56) : (waterRow f).Valid := SphereRow.verify (checkedRows f)
noncomputable def circumcenter (f : Fin 56) : Point := (waterRow f).center (waterValid f)
def physical : setup4.Valid := certify setup4 forward4 backward4 products4 seeds4

theorem coordinates (f : Fin 56) : faceTable4.coords setup4 f = true := by
    fin_cases f
    · exact xy4_0
    · exact xy4_1
    · exact xy4_2
    · exact xy4_3
    · exact xy4_4
    · exact xy4_5
    · exact xy4_6
    · exact xy4_7
    · exact xy4_8
    · exact xy4_9
    · exact xy4_10
    · exact xy4_11
    · exact xy4_12
    · exact xy4_13
    · exact xy4_14
    · exact xy4_15
    · exact xy4_16
    · exact xy4_17
    · exact xy4_18
    · exact xy4_19
    · exact xy4_20
    · exact xy4_21
    · exact xy4_22
    · exact xy4_23
    · exact xy4_24
    · exact xy4_25
    · exact xy4_26
    · exact xy4_27
    · exact xy4_28
    · exact xy4_29
    · exact xy4_30
    · exact xy4_31
    · exact xy4_32
    · exact xy4_33
    · exact xy4_34
    · exact xy4_35
    · exact xy4_36
    · exact xy4_37
    · exact xy4_38
    · exact xy4_39
    · exact xy4_40
    · exact xy4_41
    · exact xy4_42
    · exact xy4_43
    · exact xy4_44
    · exact xy4_45
    · exact xy4_46
    · exact xy4_47
    · exact xy4_48
    · exact xy4_49
    · exact xy4_50
    · exact xy4_51
    · exact xy4_52
    · exact xy4_53
    · exact xy4_54
    · exact xy4_55

theorem placed_eq_nearest (f : Fin 56) :
    placedSeeds physical f = located '' {s : Site | circumcenter f ∈ region s} := by
  ext p; rw [seed_table faceTable4 coordinates physical]
  constructor
  · rintro ⟨a,ha,eq⟩
    let h := homogeneous (faceTable4.key a.2)
    have mem : h ∈ (waterRow f).vertices := List.mem_map_of_mem ha
    obtain ⟨norm,pos,mod7,_⟩ := (waterValid f).tied _ mem
    let s : Site := ⟨h,norm,pos,mod7⟩
    exact ⟨s,((waterRow f).nearest (waterValid f) s).mpr mem,flat_inj eq.symm⟩
  · rintro ⟨s,hs,rfl⟩
    have mem := ((waterRow f).nearest (waterValid f) s).mp hs
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
    refine ⟨a,ha,?_⟩
    change homogeneous (faceTable4.key a.2) = s.val at eq
    change ((s.val.1.1 : ℝ)/s.val.2,(s.val.1.2.1 : ℝ)/s.val.2,(s.val.1.2.2 : ℝ)/s.val.2) = _
    rw [← eq]; rfl

/-- Equality of the actual solid with the hull of *all* its nearest lattice sites. -/
theorem delaunayCell (f : Fin 56) :
    cell (motion physical) setup4.kind f =
      Projective.hull (located '' {s : Site | circumcenter f ∈ region s}) := by
  rw [cellHull,placed_eq_nearest]

theorem waterEndpoint : ∃ e, assembled p4_0 [0,1] = some e ∧ validEnd p4_0 e = true ∧
    ∀ i : Fin 7, slot e i = i := by
  refine ⟨108262588198420992,?_⟩
  decide +kernel

#print axioms checkedRows
#print axioms placed_eq_nearest
#print axioms delaunayCell
#print axioms waterEndpoint
end Census.Waterman
