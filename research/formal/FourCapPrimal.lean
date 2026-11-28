import FourCapPrimalChecks

/-! Actual root-star model cells as translates of the five full-dimensional
chamber-corner residue hulls. The change of frame is spatial inversion: the
formal catalogue patches have sign product -1 and the chamber uses +1. -/
namespace Census.FourCapPrimal
open Geometry Projective SiteSolids PrimalOrbit Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

def physical : setup5.Valid := certify setup5 forward5 backward5 products5 seeds5

theorem coords (f : Fin 56) : faceTable5.coords setup5 f = true := by
  fin_cases f
  · exact xy5_0
  · exact xy5_1
  · exact xy5_2
  · exact xy5_3
  · exact xy5_4
  · exact xy5_5
  · exact xy5_6
  · exact xy5_7
  · exact xy5_8
  · exact xy5_9
  · exact xy5_10
  · exact xy5_11
  · exact xy5_12
  · exact xy5_13
  · exact xy5_14
  · exact xy5_15
  · exact xy5_16
  · exact xy5_17
  · exact xy5_18
  · exact xy5_19
  · exact xy5_20
  · exact xy5_21
  · exact xy5_22
  · exact xy5_23
  · exact xy5_24
  · exact xy5_25
  · exact xy5_26
  · exact xy5_27
  · exact xy5_28
  · exact xy5_29
  · exact xy5_30
  · exact xy5_31
  · exact xy5_32
  · exact xy5_33
  · exact xy5_34
  · exact xy5_35
  · exact xy5_36
  · exact xy5_37
  · exact xy5_38
  · exact xy5_39
  · exact xy5_40
  · exact xy5_41
  · exact xy5_42
  · exact xy5_43
  · exact xy5_44
  · exact xy5_45
  · exact xy5_46
  · exact xy5_47
  · exact xy5_48
  · exact xy5_49
  · exact xy5_50
  · exact xy5_51
  · exact xy5_52
  · exact xy5_53
  · exact xy5_54
  · exact xy5_55

def invertMatrix : M4 := fun i j => if i = j then (if i=3 then 1 else -1) else 0
def invertPlacement : Placement := ⟨invertMatrix,invertMatrix,1,1,1⟩
theorem invertValid : invertPlacement.Valid := by
  have h : Sim invertMatrix 1 := ⟨by decide,by decide +kernel,by decide +kernel⟩
  exact ⟨h,h,by decide,by decide +kernel,by decide +kernel⟩
noncomputable def antipode : Motion := Placement.motion invertValid
theorem invert_twice : Function.Involutive antipode.toEquiv :=
  act_cancel invertValid.forwardSim invertValid.backwardSim invertValid.nonzero invertValid.left

def invertKey (q : Z4) := four (-q 0) (-q 1) (-q 2) (q 3)
theorem invertKey_twice (q : Z4) : invertKey (invertKey q) = q := by
  funext j; fin_cases j <;> simp [invertKey,four]
theorem invert_rep {p : Point} {q : Z4} (h : Represents p q) :
    Represents (antipode.toEquiv p) (invertKey q) := by
  apply represents_act invertValid.forwardSim h
  refine ⟨h.1,?_⟩
  have comp (j : Fin 4) : imv invertMatrix q j = invertKey q j := by
    fin_cases j <;> simp [imv,invertMatrix,invertKey,four]
  intro i; change imv invertMatrix q i * _ = _ * imv invertMatrix q 3
  rw [comp,comp]
theorem invert_iff {p : Point} {q : Z4} :
    Represents (antipode.toEquiv p) (invertKey q) ↔ Represents p q := by
  constructor
  · intro h
    simpa only [invert_twice p,invertKey_twice] using invert_rep h
  · exact invert_rep

noncomputable def seedSet (f : Fin 56) : Set Point :=
  antipode.toEquiv '' placedSeeds physical f
noncomputable def actualCell (f : Fin 56) : Cell :=
  antipode.toEquiv '' cell (motion physical) setup5.kind f

theorem actual_hull (f : Fin 56) : actualCell f = hull (seedSet f) := by
  unfold actualCell seedSet antipode; rw [cellHull,image_hull]

theorem seedSet_iff (p : Point) (f : Fin 56) :
    p ∈ seedSet f ↔ ∃ k ∈ rowKeys f, Represents p (alignedKey k) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,eq⟩ := (seed_table faceTable5 coords physical f x).mp hx
    have entry := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (coords f)).2 a ha)
    refine ⟨a.2,List.mem_map_of_mem ha,invert_rep ?_⟩
    exact represents_flat.mpr ⟨entry.1,eq⟩
  · rintro ⟨k,hk,rep⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    refine ⟨antipode.toEquiv p,?_,invert_twice p⟩
    apply (seed_table faceTable5 coords physical f _).mpr
    refine ⟨a,ha,?_⟩
    change Represents p (invertKey _) at rep
    have back := invert_rep rep
    rw [invertKey_twice] at back
    exact (represents_flat.mp back).2

noncomputable def action (i : Fin 6) (p : Point) := (FourCap.mirror i).toEquiv p

theorem move_rep (i : Fin 6) {q r : Z4} {p : Point} (hq : Represents p q)
    (hr : samePlace (imv (integerMirror i) q) r) : Represents (action i p) r := by
  rw [integerMirror_eq] at hr
  exact represents_act (FourCap.mirrorSim i) hq hr

/-- Words of arbitrary length in all the incident mirrors, with no word-length cutoff. -/
theorem residueSites (c : Fin 8) :
    orbit action (table c).mirrors origin = {p | ∃ j, Represents p ((D c).vertex j)} := by
  apply orbit_eq_vertices
  · rw [rootCert]
    apply represents_flat.mpr
    exact ⟨by decide,by norm_num [flat,xyz,origin,keyPoint,four]⟩
  · intro j i hi p hp
    exact move_rep _ hp (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (closedCert c) j (List.mem_finRange j)) i hi))
  · exact of_decide_eq_true (treeCert c)

theorem baseSeeds_eq_orbit (b : Fin 5) :
    seedSet (baseFace b) = orbit action (table (baseCorner b)).mirrors origin := by
  rw [residueSites]
  obtain ⟨toCommon,toRow⟩ := Bool.and_eq_true_iff.mp (baseCert b)
  ext p
  rw [seedSet_iff]
  constructor
  · rintro ⟨k,hk,rep⟩
    have hm : k ∈ commonKeys b := by simpa using List.all_eq_true.mp toCommon k hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨j,rep⟩
  · rintro ⟨j,hj⟩
    let k := (table (baseCorner b)).ids[j.val]!
    have seen : k ∈ commonKeys b := List.mem_map_of_mem (List.mem_finRange j)
    exact ⟨k,by simpa using List.all_eq_true.mp toRow k seen,hj⟩

theorem baseCell_eq_residueHull (b : Fin 5) :
    actualCell (baseFace b) = hull (orbit action (table (baseCorner b)).mirrors origin) := by
  rw [actual_hull,baseSeeds_eq_orbit]

theorem key_step (i : Fin 3) {k : Nat} (hk : k < indexCount) :
    samePlace (imv (integerMirror (passive i)) (alignedKey k)) (alignedKey (onKey i k)) := by
  have hk' : k < 547 := hk
  let b : Fin 18 := ⟨k / 32,by omega⟩
  have sub : k % 32 ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have atKey := List.all_eq_true.mp (keyCert i b) (k%32) sub
  have re : 32 * b.val + k % 32 = k := Nat.div_add_mod k 32
  simp only [re,decide_eq_true hk] at atKey
  exact of_decide_eq_true (by simpa using atKey)

theorem passive_forward (i : Fin 3) (f : Fin 56) :
    action (passive i) '' seedSet f ⊆ seedSet (onFace i f) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨k,hk,rep⟩ := (seedSet_iff p f).mp hp
  obtain ⟨bounds,allFaces⟩ := Bool.and_eq_true_iff.mp (faceCert f)
  have tests := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allFaces i (List.mem_finRange i))
  apply (seedSet_iff _ _).mpr
  exact ⟨onKey i k,by simpa using List.all_eq_true.mp tests.2 k hk,
    move_rep _ rep (key_step i (of_decide_eq_true (List.all_eq_true.mp bounds k hk)))⟩

theorem passive_seeds (i : Fin 3) (f : Fin 56) :
    action (passive i) '' seedSet f = seedSet (onFace i f) := by
  apply Subset.antisymm (passive_forward i f)
  intro p hp
  have inv : onFace i (onFace i f) = f := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (faceCert f)).2 i (List.mem_finRange i))).1
  have e := passive_forward i (onFace i f) ⟨p,hp,rfl⟩
  rw [inv] at e
  exact ⟨_,e,FourCap.mirror_involutive _ p⟩

theorem passive_cells (i : Fin 3) (f : Fin 56) :
    action (passive i) '' actualCell f = actualCell (onFace i f) := by
  simp only [actual_hull]
  change (Placement.motion (FourCap.mirrorPlacement_valid _)).toEquiv '' _ = _
  rw [image_hull]
  exact congrArg hull (passive_seeds i f)

/-- Every one of the 56 concrete full solids at the seed is a passive-mirror
translate of one of the five corner residue hulls. -/
theorem everyCell (f : Fin 56) : ∃ (b : Fin 5) (w : List (Fin 6)),
    (∀ i ∈ w, i ∈ ([3,4,5] : List (Fin 6))) ∧
    actualCell f = word action w '' hull (orbit action (table (baseCorner b)).mirrors origin) := by
  induction f using (measure depthFace).wf.induction with
  | h f ih =>
    rcases faceTree f with ⟨b,rfl⟩ | ⟨back,lt⟩
    · exact ⟨b,[],by simp,by simpa only [word,Set.image_id] using baseCell_eq_residueHull b⟩
    · obtain ⟨b,w,hw,hc⟩ := ih (upFace f) lt
      refine ⟨b,passive (viaFace f)::w,?_,?_⟩
      · have pass (i : Fin 3) : passive i ∈ ([3,4,5] : List (Fin 6)) := by fin_cases i <;> decide
        simpa using And.intro (pass _) hw
      · calc
          actualCell f = actualCell (onFace (viaFace f) (upFace f)) := congrArg actualCell back.symm
          _ = action (passive (viaFace f)) '' actualCell (upFace f) := (passive_cells _ _).symm
          _ = _ := by rw [hc,Set.image_image]; rfl

/-- A genuine family of distinct full-dimensional model cells, with the metric
and exact placements already certified by the site-star development. -/
theorem distinctCells : Function.Injective actualCell := by
  intro f g eq
  apply cells_distinct physical SiteFan.cert5
  exact (Set.image_injective.mpr antipode.toEquiv.injective) eq

theorem actualModel (f : Fin 56) :
    modelCopy (actualCell f) (setup5.kind f) ((motion physical f).then antipode) := by
  change antipode.toEquiv '' ((motion physical f).toEquiv '' solid _) =
    ((motion physical f).then antipode).toEquiv '' solid _
  rw [Set.image_image]; rfl

#print axioms residueSites
#print axioms baseCell_eq_residueHull
#print axioms everyCell
#print axioms distinctCells
end Census.FourCapPrimal
