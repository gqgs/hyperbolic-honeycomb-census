import trivial_search_compact
import trivial_search_p2_5
import TrivialMaskTables
import BitRupP25Compact

namespace Census.TrivialCompact.P25Slice
open TrivialMask TrivialChain.p2_5 BitRup.P25Compact BitRup.Sparse
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def hints : Array Hint := #[(.row 4),(.row 6),.clash,.clash,.clash,.clash,.clash,.clash,.clash,.clash,.clash,.clash,.clash,.clash,(.polygon 40),(.polygon 48),(.polygon 48),(.polygon 48),(.polygon 52),(.polygon 52),(.polygon 52),(.polygon 64),(.polygon 64),(.polygon 72),(.polygon 76),(.polygon 76),(.polygon 76),(.polygon 76),(.polygon 76),(.polygon 76),(.polygon 76),(.polygon 76),(.polygon 76),(.polygon 80),(.polygon 100),(.polygon 170),(.polygon 242),(.polygon 250),(.polygon 272),(.polygon 282),(.blocker 0),(.blocker 1),(.blocker 2),(.blocker 3),(.polygon 125),(.polygon 103),(.polygon 113),(.polygon 239),(.polygon 83),(.polygon 271),(.polygon 249),(.polygon 249),(.polygon 125),(.polygon 103),(.polygon 93)]
def blockerIds : Array Nat := #[31908,31909,31910,31911]
def blockers : Array Nat := #[95138927525049982042659769518805205287310991420547713970059138879605878727366545222075494930401523679323234368,95138927525049982042659769518805205287310991420547713970059138879605878727366545229503021829318216457232850960,95138927525049982042659769518805205287310991420547713970059138879605878727366707478876302394199668618178863232,95138927525049982042659769518805205287310991420547713970059138879605878728031199782930101356721994297793060896]
def ban (b : Nat) := blockers[b]!

private theorem check0 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (0+d)) hints[0+d]!) = true := by decide +kernel
private theorem check5 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (5+d)) hints[5+d]!) = true := by decide +kernel
private theorem check10 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (10+d)) hints[10+d]!) = true := by decide +kernel
private theorem check15 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (15+d)) hints[15+d]!) = true := by decide +kernel
private theorem check20 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (20+d)) hints[20+d]!) = true := by decide +kernel
private theorem check25 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (25+d)) hints[25+d]!) = true := by decide +kernel
private theorem check30 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (30+d)) hints[30+d]!) = true := by decide +kernel
private theorem check35 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (35+d)) hints[35+d]!) = true := by decide +kernel
private theorem check40 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (40+d)) hints[40+d]!) = true := by decide +kernel
private theorem check45 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (45+d)) hints[45+d]!) = true := by decide +kernel
private theorem check50 : (List.range 5).all (fun d =>
    check problem index ban 4 (row (50+d)) hints[50+d]!) = true := by decide +kernel
theorem checked (j : Nat) (hj : j<55) :
    check problem index ban 4 (row j) hints[j]! = true := by
  by_cases h0 : j<5
  · have h := List.all_eq_true.mp check0 (j-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(j-0)=j by omega] using h
  by_cases h5 : j<10
  · have h := List.all_eq_true.mp check5 (j-5) (List.mem_range.mpr (by omega))
    simpa only [show 5+(j-5)=j by omega] using h
  by_cases h10 : j<15
  · have h := List.all_eq_true.mp check10 (j-10) (List.mem_range.mpr (by omega))
    simpa only [show 10+(j-10)=j by omega] using h
  by_cases h15 : j<20
  · have h := List.all_eq_true.mp check15 (j-15) (List.mem_range.mpr (by omega))
    simpa only [show 15+(j-15)=j by omega] using h
  by_cases h20 : j<25
  · have h := List.all_eq_true.mp check20 (j-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(j-20)=j by omega] using h
  by_cases h25 : j<30
  · have h := List.all_eq_true.mp check25 (j-25) (List.mem_range.mpr (by omega))
    simpa only [show 25+(j-25)=j by omega] using h
  by_cases h30 : j<35
  · have h := List.all_eq_true.mp check30 (j-30) (List.mem_range.mpr (by omega))
    simpa only [show 30+(j-30)=j by omega] using h
  by_cases h35 : j<40
  · have h := List.all_eq_true.mp check35 (j-35) (List.mem_range.mpr (by omega))
    simpa only [show 35+(j-35)=j by omega] using h
  by_cases h40 : j<45
  · have h := List.all_eq_true.mp check40 (j-40) (List.mem_range.mpr (by omega))
    simpa only [show 40+(j-40)=j by omega] using h
  by_cases h45 : j<50
  · have h := List.all_eq_true.mp check45 (j-45) (List.mem_range.mpr (by omega))
    simpa only [show 45+(j-45)=j by omega] using h
  have h := List.all_eq_true.mp check50 (j-50) (List.mem_range.mpr (by omega))
  simpa only [show 50+(j-50)=j by omega] using h
theorem rowHit0 : rowOK problem (ban 0)=true := by decide +kernel
theorem accepted0 : leaf problem (ban 0)=1 := by decide +kernel
theorem rowHit1 : rowOK problem (ban 1)=true := by decide +kernel
theorem accepted1 : leaf problem (ban 1)=1 := by decide +kernel
theorem rowHit2 : rowOK problem (ban 2)=true := by decide +kernel
theorem accepted2 : leaf problem (ban 2)=1 := by decide +kernel
theorem rowHit3 : rowOK problem (ban 3)=true := by decide +kernel
theorem accepted3 : leaf problem (ban 3)=1 := by decide +kernel

theorem hits (b : Nat) (hb : b<4) : rowOK problem (ban b)=true := by
  by_cases b0 : b=0
  · simpa only [b0] using rowHit0
  by_cases b1 : b=1
  · simpa only [b1] using rowHit1
  by_cases b2 : b=2
  · simpa only [b2] using rowHit2
  have eq : b=3 := by omega
  simpa only [eq] using rowHit3

theorem outside (ids : List Nat) (sol : ids∈fullSolutions problem)
    (different : ∀ b<4, mask ids≠ban b) : Outside ban 4 ids := by
  intro b hb sub
  apply different b hb
  apply exact_of_meets good_p2_5 _ sol sub
  intro r hr
  have h := beq_iff_eq.mp (List.all_eq_true.mp (hits b hb) r hr)
  obtain ⟨a,one⟩ := List.length_eq_one_iff.mp
    (show (r.filter (ban b).testBit).length=1 by simpa [List.countP_eq_length_filter] using h)
  exact ⟨a,List.mem_filter.mp (one ▸ (by simp : a ∈ [a]))⟩

theorem antecedents (ids : List Nat) (sol : ids∈fullSolutions problem)
    (different : ∀ b<4, mask ids≠ban b) (j : Nat) (hj : j<55) :
    Satisfies (mask ids).testBit (row j) :=
  clause_sound problem cleanOptions good_p2_5 index indexed ban 4 ids sol
    (outside ids sol different) (row j) hints[j]! (checked j hj)

theorem reached133164 (ids : List Nat) (sol : ids∈fullSolutions problem)
    (different : ∀ b<4, mask ids≠ban b) : Satisfies (mask ids).testBit (row 58) :=
  consequence _ (antecedents ids sol different)

#print axioms reached133164
end Census.TrivialCompact.P25Slice
