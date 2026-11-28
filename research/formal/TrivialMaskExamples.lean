import TrivialMaskTables
import TrivialMaskReplay

namespace Census.TrivialMask
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- A full small-table replay checks row choice, child pointers, the terminal
and equality to the original selector in a single closed application. -/
private def noRules (p : Problem) : Rules p where
  reject := fun _ _ => false
  imply := fun _ _ _ => false
  reject_sound := by simp
  imply_sound := by simp

theorem small_replay : (fullSolutions p4_0).length = 1 :=
  certified_length p4_0 (good_checked p4_0 1024 (by decide +kernel) (by decide +kernel))
    (noRules _) #[.split 1 1,.split 0 2,.done] 3 1 (by decide +kernel)

/-- One explicit terminal among the 336-flag problem's raw marked solutions. -/
def sample_p0_5 : Nat := 116708264126191579950348547313321273880251869547323538113441682127818544121641416998591691517300972816243060309512509259609629360627885044985046765050781499394
theorem sample_p0_5_count : count p0_5 sample_p0_5 = 1 :=
  (terminal p0_5 good_p0_5 sample_p0_5 (by decide +kernel)).trans (by decide +kernel)

#print axioms sample_p0_5_count
/-- One explicit terminal among the 336-flag problem's raw marked solutions. -/
def sample_p1_4 : Nat := 5619299776816372871087255839794044668077720168369838586857680891713292651107138778928724439710873302700757378019496546009090
theorem sample_p1_4_count : count p1_4 sample_p1_4 = 1 :=
  (terminal p1_4 good_p1_4 sample_p1_4 (by decide +kernel)).trans (by decide +kernel)

#print axioms sample_p1_4_count
/-- One explicit terminal among the 336-flag problem's raw marked solutions. -/
def sample_p2_5 : Nat := 18347988928220945780066586662588391262484633082484716870665486091618328668562427265133184766205294538663936
theorem sample_p2_5_count : count p2_5 sample_p2_5 = 1 :=
  (terminal p2_5 good_p2_5 sample_p2_5 (by decide +kernel)).trans (by decide +kernel)

#print axioms sample_p2_5_count

#print axioms small_replay
end Census.TrivialMask
