import DeadOptionsP25
import DeadOptionsRup

namespace Census.DeadOptions.P25.Split
open TrivialMask TrivialChain.p2_5 BitRup.Sparse
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c5 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [149,151,181,183,209,211,213,215,217,219,221,223,225,227,229,231,233,235] :=
  geometric cleanOptions good_p2_5 index indexed [149,151,181,183,209,211,213,215,217,219,221,223,225,227,229,231,233,235] (.row 5) (by decide +kernel) sol

private theorem c6 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [153,155,185,187,213,215,237,239,241,243,245,247,249,251,253,255,257,259] :=
  geometric cleanOptions good_p2_5 index indexed [153,155,185,187,213,215,237,239,241,243,245,247,249,251,253,255,257,259] (.row 6) (by decide +kernel) sol

private theorem c14 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [517,519,521,523,525,527] :=
  geometric cleanOptions good_p2_5 index indexed [517,519,521,523,525,527] (.row 14) (by decide +kernel) sol

private theorem c16 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [521,523,537,539,541,543] :=
  geometric cleanOptions good_p2_5 index indexed [521,523,537,539,541,543] (.row 16) (by decide +kernel) sol

private theorem c19 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [165,167,197,199,225,227,249,251,453,455,549,551,593,595,597,599,601,603] :=
  geometric cleanOptions good_p2_5 index indexed [165,167,197,199,225,227,249,251,453,455,549,551,593,595,597,599,601,603] (.row 19) (by decide +kernel) sol

private theorem c22 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [169,171,201,203,229,231,253,255,457,459,553,555,597,599,657,659,661,663] :=
  geometric cleanOptions good_p2_5 index indexed [169,171,201,203,229,231,253,255,457,459,553,555,597,599,657,659,661,663] (.row 22) (by decide +kernel) sol

private theorem c24 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [69,71,125,127,297,299,345,347,389,391,429,431,485,487,577,579,617,619,641,643,669,671,685,687,689,691,693,695,697,699] :=
  geometric cleanOptions good_p2_5 index indexed [69,71,125,127,297,299,345,347,389,391,429,431,485,487,577,579,617,619,641,643,669,671,685,687,689,691,693,695,697,699] (.row 24) (by decide +kernel) sol

private theorem c26 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [73,75,129,131,301,303,349,351,393,395,433,435,489,491,581,583,621,623,645,647,673,675,689,691,705,707,709,711,713,715] :=
  geometric cleanOptions good_p2_5 index indexed [73,75,129,131,301,303,349,351,393,395,433,435,489,491,581,583,621,623,645,647,673,675,689,691,705,707,709,711,713,715] (.row 26) (by decide +kernel) sol

private theorem c29 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [525,527,541,543,729,731] :=
  geometric cleanOptions good_p2_5 index indexed [525,527,541,543,729,731] (.row 29) (by decide +kernel) sol

private theorem c1597 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [244,220] :=
  geometric cleanOptions good_p2_5 index indexed [244,220] .clash (by decide +kernel) sol

private theorem c1630 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [248,224] :=
  geometric cleanOptions good_p2_5 index indexed [248,224] .clash (by decide +kernel) sol

private theorem c1708 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [256,232] :=
  geometric cleanOptions good_p2_5 index indexed [256,232] .clash (by decide +kernel) sol

private theorem c4196 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,466] :=
  geometric cleanOptions good_p2_5 index indexed [468,466] .clash (by decide +kernel) sol

private theorem c4223 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [470,468] :=
  geometric cleanOptions good_p2_5 index indexed [470,468] .clash (by decide +kernel) sol

private theorem c4433 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [484,468] :=
  geometric cleanOptions good_p2_5 index indexed [484,468] .clash (by decide +kernel) sol

private theorem c4467 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [486,468] :=
  geometric cleanOptions good_p2_5 index indexed [486,468] .clash (by decide +kernel) sol

private theorem c4502 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [488,468] :=
  geometric cleanOptions good_p2_5 index indexed [488,468] .clash (by decide +kernel) sol

private theorem c4538 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [490,468] :=
  geometric cleanOptions good_p2_5 index indexed [490,468] .clash (by decide +kernel) sol

private theorem c4792 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [524,522] :=
  geometric cleanOptions good_p2_5 index indexed [524,522] .clash (by decide +kernel) sol

private theorem c4796 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [526,522] :=
  geometric cleanOptions good_p2_5 index indexed [526,522] .clash (by decide +kernel) sol

private theorem c4842 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [540,522] :=
  geometric cleanOptions good_p2_5 index indexed [540,522] .clash (by decide +kernel) sol

private theorem c4843 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [540,524] :=
  geometric cleanOptions good_p2_5 index indexed [540,524] .clash (by decide +kernel) sol

private theorem c4844 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [540,526] :=
  geometric cleanOptions good_p2_5 index indexed [540,526] .clash (by decide +kernel) sol

private theorem c4848 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [542,522] :=
  geometric cleanOptions good_p2_5 index indexed [542,522] .clash (by decide +kernel) sol

private theorem c4849 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [542,524] :=
  geometric cleanOptions good_p2_5 index indexed [542,524] .clash (by decide +kernel) sol

private theorem c4850 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [542,526] :=
  geometric cleanOptions good_p2_5 index indexed [542,526] .clash (by decide +kernel) sol

private theorem c5048 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [562,468] :=
  geometric cleanOptions good_p2_5 index indexed [562,468] .clash (by decide +kernel) sol

private theorem c5306 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [578,468] :=
  geometric cleanOptions good_p2_5 index indexed [578,468] .clash (by decide +kernel) sol

private theorem c5343 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [580,468] :=
  geometric cleanOptions good_p2_5 index indexed [580,468] .clash (by decide +kernel) sol

private theorem c5682 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [602,256] :=
  geometric cleanOptions good_p2_5 index indexed [602,256] .clash (by decide +kernel) sol

private theorem c6923 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,666] :=
  geometric cleanOptions good_p2_5 index indexed [672,666] .clash (by decide +kernel) sol

private theorem c7341 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,676] :=
  geometric cleanOptions good_p2_5 index indexed [692,676] .clash (by decide +kernel) sol

private theorem c7625 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [708,692] :=
  geometric cleanOptions good_p2_5 index indexed [708,692] .clash (by decide +kernel) sol

private theorem c7675 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [710,692] :=
  geometric cleanOptions good_p2_5 index indexed [710,692] .clash (by decide +kernel) sol

private theorem c8665 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,68] :=
  geometric cleanOptions good_p2_5 index indexed [468,68] (.polygon 18) (by decide +kernel) sol

private theorem c8717 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,72] :=
  geometric cleanOptions good_p2_5 index indexed [468,72] (.polygon 18) (by decide +kernel) sol

private theorem c9337 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,70] :=
  geometric cleanOptions good_p2_5 index indexed [468,70] (.polygon 20) (by decide +kernel) sol

private theorem c9385 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,74] :=
  geometric cleanOptions good_p2_5 index indexed [468,74] (.polygon 20) (by decide +kernel) sol

private theorem c9989 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,124] :=
  geometric cleanOptions good_p2_5 index indexed [468,124] (.polygon 28) (by decide +kernel) sol

private theorem c10037 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,128] :=
  geometric cleanOptions good_p2_5 index indexed [468,128] (.polygon 28) (by decide +kernel) sol

private theorem c10611 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,126] :=
  geometric cleanOptions good_p2_5 index indexed [468,126] (.polygon 30) (by decide +kernel) sol

private theorem c10655 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,130] :=
  geometric cleanOptions good_p2_5 index indexed [468,130] (.polygon 30) (by decide +kernel) sol

private theorem c10813 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,150] :=
  geometric cleanOptions good_p2_5 index indexed [468,150] (.polygon 36) (by decide +kernel) sol

private theorem c10853 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,154] :=
  geometric cleanOptions good_p2_5 index indexed [468,154] (.polygon 36) (by decide +kernel) sol

private theorem c10928 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [256,164,181] :=
  geometric cleanOptions good_p2_5 index indexed [256,164,181] (.polygon 36) (by decide +kernel) sol

private theorem c10998 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,170] :=
  geometric cleanOptions good_p2_5 index indexed [672,170] (.polygon 36) (by decide +kernel) sol

private theorem c11098 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,148] :=
  geometric cleanOptions good_p2_5 index indexed [468,148] (.polygon 40) (by decide +kernel) sol

private theorem c11138 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,152] :=
  geometric cleanOptions good_p2_5 index indexed [468,152] (.polygon 40) (by decide +kernel) sol

private theorem c11251 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [256,166,217] :=
  geometric cleanOptions good_p2_5 index indexed [256,166,217] (.polygon 40) (by decide +kernel) sol

private theorem c11281 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,168] :=
  geometric cleanOptions good_p2_5 index indexed [672,168] (.polygon 40) (by decide +kernel) sol

private theorem c11392 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,182] :=
  geometric cleanOptions good_p2_5 index indexed [468,182] (.polygon 48) (by decide +kernel) sol

private theorem c11430 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,186] :=
  geometric cleanOptions good_p2_5 index indexed [468,186] (.polygon 48) (by decide +kernel) sol

private theorem c11499 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [256,196,149] :=
  geometric cleanOptions good_p2_5 index indexed [256,196,149] (.polygon 48) (by decide +kernel) sol

private theorem c11567 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,202] :=
  geometric cleanOptions good_p2_5 index indexed [672,202] (.polygon 48) (by decide +kernel) sol

private theorem c11648 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,180] :=
  geometric cleanOptions good_p2_5 index indexed [468,180] (.polygon 52) (by decide +kernel) sol

private theorem c11686 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,184] :=
  geometric cleanOptions good_p2_5 index indexed [468,184] (.polygon 52) (by decide +kernel) sol

private theorem c11792 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [256,198,219] :=
  geometric cleanOptions good_p2_5 index indexed [256,198,219] (.polygon 52) (by decide +kernel) sol

private theorem c11822 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,200] :=
  geometric cleanOptions good_p2_5 index indexed [672,200] (.polygon 52) (by decide +kernel) sol

private theorem c11939 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,210] :=
  geometric cleanOptions good_p2_5 index indexed [468,210] (.polygon 60) (by decide +kernel) sol

private theorem c11964 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,214] :=
  geometric cleanOptions good_p2_5 index indexed [468,214] (.polygon 60) (by decide +kernel) sol

private theorem c11996 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [252,220] :=
  geometric cleanOptions good_p2_5 index indexed [252,220] (.polygon 60) (by decide +kernel) sol

private theorem c12032 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [256,224] :=
  geometric cleanOptions good_p2_5 index indexed [256,224] (.polygon 60) (by decide +kernel) sol

private theorem c12104 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [248,232] :=
  geometric cleanOptions good_p2_5 index indexed [248,232] (.polygon 60) (by decide +kernel) sol

private theorem c12319 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [694,224,491] :=
  geometric cleanOptions good_p2_5 index indexed [694,224,491] (.polygon 64) (by decide +kernel) sol

private theorem c12354 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [668,228,491] :=
  geometric cleanOptions good_p2_5 index indexed [668,228,491] (.polygon 64) (by decide +kernel) sol

private theorem c12356 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,228,487] :=
  geometric cleanOptions good_p2_5 index indexed [672,228,487] (.polygon 64) (by decide +kernel) sol

private theorem c12465 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,238] :=
  geometric cleanOptions good_p2_5 index indexed [468,238] (.polygon 72) (by decide +kernel) sol

private theorem c12599 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [452,256,151] :=
  geometric cleanOptions good_p2_5 index indexed [452,256,151] (.polygon 72) (by decide +kernel) sol

private theorem c12600 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [454,256,183] :=
  geometric cleanOptions good_p2_5 index indexed [454,256,183] (.polygon 72) (by decide +kernel) sol

private theorem c12602 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [550,256] :=
  geometric cleanOptions good_p2_5 index indexed [550,256] (.polygon 72) (by decide +kernel) sol

private theorem c12604 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [594,256] :=
  geometric cleanOptions good_p2_5 index indexed [594,256] (.polygon 72) (by decide +kernel) sol

private theorem c12605 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [596,256,221] :=
  geometric cleanOptions good_p2_5 index indexed [596,256,221] (.polygon 72) (by decide +kernel) sol

private theorem c12606 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [598,256] :=
  geometric cleanOptions good_p2_5 index indexed [598,256] (.polygon 72) (by decide +kernel) sol

private theorem c12741 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [670,244,489] :=
  geometric cleanOptions good_p2_5 index indexed [670,244,489] (.polygon 76) (by decide +kernel) sol

private theorem c12774 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,248,471] :=
  geometric cleanOptions good_p2_5 index indexed [692,248,471] (.polygon 76) (by decide +kernel) sol

private theorem c12775 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [694,248,489] :=
  geometric cleanOptions good_p2_5 index indexed [694,248,489] (.polygon 76) (by decide +kernel) sol

private theorem c12809 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [670,252,471] :=
  geometric cleanOptions good_p2_5 index indexed [670,252,471] (.polygon 76) (by decide +kernel) sol

private theorem c12810 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,252,485] :=
  geometric cleanOptions good_p2_5 index indexed [672,252,485] (.polygon 76) (by decide +kernel) sol

private theorem c12813 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [678,252] :=
  geometric cleanOptions good_p2_5 index indexed [678,252] (.polygon 76) (by decide +kernel) sol

private theorem c12842 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,256,489] :=
  geometric cleanOptions good_p2_5 index indexed [692,256,489] (.polygon 76) (by decide +kernel) sol

private theorem c12843 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [694,256,471] :=
  geometric cleanOptions good_p2_5 index indexed [694,256,471] (.polygon 76) (by decide +kernel) sol

private theorem c13234 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,296] :=
  geometric cleanOptions good_p2_5 index indexed [468,296] (.polygon 80) (by decide +kernel) sol

private theorem c13278 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,300] :=
  geometric cleanOptions good_p2_5 index indexed [468,300] (.polygon 80) (by decide +kernel) sol

private theorem c13750 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,298] :=
  geometric cleanOptions good_p2_5 index indexed [468,298] (.polygon 84) (by decide +kernel) sol

private theorem c13790 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,302] :=
  geometric cleanOptions good_p2_5 index indexed [468,302] (.polygon 84) (by decide +kernel) sol

private theorem c14241 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,344] :=
  geometric cleanOptions good_p2_5 index indexed [468,344] (.polygon 90) (by decide +kernel) sol

private theorem c14281 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,348] :=
  geometric cleanOptions good_p2_5 index indexed [468,348] (.polygon 90) (by decide +kernel) sol

private theorem c14703 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,346] :=
  geometric cleanOptions good_p2_5 index indexed [468,346] (.polygon 94) (by decide +kernel) sol

private theorem c14739 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,350] :=
  geometric cleanOptions good_p2_5 index indexed [468,350] (.polygon 94) (by decide +kernel) sol

private theorem c15182 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,388] :=
  geometric cleanOptions good_p2_5 index indexed [468,388] (.polygon 100) (by decide +kernel) sol

private theorem c15218 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,392] :=
  geometric cleanOptions good_p2_5 index indexed [468,392] (.polygon 100) (by decide +kernel) sol

private theorem c15622 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,390] :=
  geometric cleanOptions good_p2_5 index indexed [468,390] (.polygon 104) (by decide +kernel) sol

private theorem c15654 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,394] :=
  geometric cleanOptions good_p2_5 index indexed [468,394] (.polygon 104) (by decide +kernel) sol

private theorem c16049 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,428] :=
  geometric cleanOptions good_p2_5 index indexed [468,428] (.polygon 110) (by decide +kernel) sol

private theorem c16081 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,432] :=
  geometric cleanOptions good_p2_5 index indexed [468,432] (.polygon 110) (by decide +kernel) sol

private theorem c16443 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,430] :=
  geometric cleanOptions good_p2_5 index indexed [468,430] (.polygon 114) (by decide +kernel) sol

private theorem c16471 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,434] :=
  geometric cleanOptions good_p2_5 index indexed [468,434] (.polygon 114) (by decide +kernel) sol

private theorem c16595 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,218] :=
  geometric cleanOptions good_p2_5 index indexed [468,218] (.polygon 120) (by decide +kernel) sol

private theorem c16621 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,242] :=
  geometric cleanOptions good_p2_5 index indexed [468,242] (.polygon 120) (by decide +kernel) sol

private theorem c16719 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,458] :=
  geometric cleanOptions good_p2_5 index indexed [672,458] (.polygon 120) (by decide +kernel) sol

private theorem c16751 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,216] :=
  geometric cleanOptions good_p2_5 index indexed [468,216] (.polygon 122) (by decide +kernel) sol

private theorem c16777 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,240] :=
  geometric cleanOptions good_p2_5 index indexed [468,240] (.polygon 122) (by decide +kernel) sol

private theorem c16877 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,456] :=
  geometric cleanOptions good_p2_5 index indexed [672,456] (.polygon 122) (by decide +kernel) sol

private theorem c17129 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [616,468] :=
  geometric cleanOptions good_p2_5 index indexed [616,468] (.polygon 132) (by decide +kernel) sol

private theorem c17130 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [618,468] :=
  geometric cleanOptions good_p2_5 index indexed [618,468] (.polygon 132) (by decide +kernel) sol

private theorem c17131 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [640,468] :=
  geometric cleanOptions good_p2_5 index indexed [640,468] (.polygon 132) (by decide +kernel) sol

private theorem c17132 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [642,468] :=
  geometric cleanOptions good_p2_5 index indexed [642,468] (.polygon 132) (by decide +kernel) sol

private theorem c17133 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [668,468,221] :=
  geometric cleanOptions good_p2_5 index indexed [668,468,221] (.polygon 132) (by decide +kernel) sol

private theorem c17136 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [686,468] :=
  geometric cleanOptions good_p2_5 index indexed [686,468] (.polygon 132) (by decide +kernel) sol

private theorem c17138 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [690,468] :=
  geometric cleanOptions good_p2_5 index indexed [690,468] (.polygon 132) (by decide +kernel) sol

private theorem c17141 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [696,468] :=
  geometric cleanOptions good_p2_5 index indexed [696,468] (.polygon 132) (by decide +kernel) sol

private theorem c17142 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [698,468] :=
  geometric cleanOptions good_p2_5 index indexed [698,468] (.polygon 132) (by decide +kernel) sol

private theorem c17537 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [620,468] :=
  geometric cleanOptions good_p2_5 index indexed [620,468] (.polygon 134) (by decide +kernel) sol

private theorem c17538 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [622,468] :=
  geometric cleanOptions good_p2_5 index indexed [622,468] (.polygon 134) (by decide +kernel) sol

private theorem c17539 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [644,468] :=
  geometric cleanOptions good_p2_5 index indexed [644,468] (.polygon 134) (by decide +kernel) sol

private theorem c17540 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [646,468] :=
  geometric cleanOptions good_p2_5 index indexed [646,468] (.polygon 134) (by decide +kernel) sol

private theorem c17541 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,468,245] :=
  geometric cleanOptions good_p2_5 index indexed [672,468,245] (.polygon 134) (by decide +kernel) sol

private theorem c17544 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [706,468] :=
  geometric cleanOptions good_p2_5 index indexed [706,468] (.polygon 134) (by decide +kernel) sol

private theorem c17545 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [708,468,249] :=
  geometric cleanOptions good_p2_5 index indexed [708,468,249] (.polygon 134) (by decide +kernel) sol

private theorem c17546 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [710,468,257] :=
  geometric cleanOptions good_p2_5 index indexed [710,468,257] (.polygon 134) (by decide +kernel) sol

private theorem c17547 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [712,468] :=
  geometric cleanOptions good_p2_5 index indexed [712,468] (.polygon 134) (by decide +kernel) sol

private theorem c17548 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [714,468] :=
  geometric cleanOptions good_p2_5 index indexed [714,468] (.polygon 134) (by decide +kernel) sol

private theorem c17706 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [516,468] :=
  geometric cleanOptions good_p2_5 index indexed [516,468] (.polygon 136) (by decide +kernel) sol

private theorem c17707 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [520,468] :=
  geometric cleanOptions good_p2_5 index indexed [520,468] (.polygon 136) (by decide +kernel) sol

private theorem c17711 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [536,468] :=
  geometric cleanOptions good_p2_5 index indexed [536,468] (.polygon 138) (by decide +kernel) sol

private theorem c17852 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [668,526] :=
  geometric cleanOptions good_p2_5 index indexed [668,526] (.polygon 164) (by decide +kernel) sol

private theorem c17924 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [708,540] :=
  geometric cleanOptions good_p2_5 index indexed [708,540] (.polygon 190) (by decide +kernel) sol

private theorem c17925 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [710,540] :=
  geometric cleanOptions good_p2_5 index indexed [710,540] (.polygon 190) (by decide +kernel) sol

private theorem c17945 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [256,220,597] :=
  geometric cleanOptions good_p2_5 index indexed [256,220,597] (.polygon 202) (by decide +kernel) sol

private theorem c17947 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,222] :=
  geometric cleanOptions good_p2_5 index indexed [468,222] (.polygon 202) (by decide +kernel) sol

private theorem c17966 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,246] :=
  geometric cleanOptions good_p2_5 index indexed [468,246] (.polygon 202) (by decide +kernel) sol

private theorem c18040 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,554] :=
  geometric cleanOptions good_p2_5 index indexed [672,554] (.polygon 202) (by decide +kernel) sol

private theorem c18086 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,220,669] :=
  geometric cleanOptions good_p2_5 index indexed [468,220,669] (.polygon 204) (by decide +kernel) sol

private theorem c18105 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,244,673] :=
  geometric cleanOptions good_p2_5 index indexed [468,244,673] (.polygon 204) (by decide +kernel) sol

private theorem c18397 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,224,693] :=
  geometric cleanOptions good_p2_5 index indexed [468,224,693] (.polygon 212) (by decide +kernel) sol

private theorem c18398 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,226] :=
  geometric cleanOptions good_p2_5 index indexed [468,226] (.polygon 212) (by decide +kernel) sol

private theorem c18400 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,230] :=
  geometric cleanOptions good_p2_5 index indexed [468,230] (.polygon 212) (by decide +kernel) sol

private theorem c18402 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,234] :=
  geometric cleanOptions good_p2_5 index indexed [468,234] (.polygon 212) (by decide +kernel) sol

private theorem c18686 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,248,709] :=
  geometric cleanOptions good_p2_5 index indexed [468,248,709] (.polygon 214) (by decide +kernel) sol

private theorem c18687 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,250] :=
  geometric cleanOptions good_p2_5 index indexed [468,250] (.polygon 214) (by decide +kernel) sol

private theorem c18688 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,252,675] :=
  geometric cleanOptions good_p2_5 index indexed [468,252,675] (.polygon 214) (by decide +kernel) sol

private theorem c18689 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,254] :=
  geometric cleanOptions good_p2_5 index indexed [468,254] (.polygon 214) (by decide +kernel) sol

private theorem c18690 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,256,711] :=
  geometric cleanOptions good_p2_5 index indexed [468,256,711] (.polygon 214) (by decide +kernel) sol

private theorem c18691 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,258] :=
  geometric cleanOptions good_p2_5 index indexed [468,258] (.polygon 214) (by decide +kernel) sol

private theorem c18907 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,598] :=
  geometric cleanOptions good_p2_5 index indexed [672,598] (.polygon 224) (by decide +kernel) sol

private theorem c20002 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,658] :=
  geometric cleanOptions good_p2_5 index indexed [672,658] (.polygon 250) (by decide +kernel) sol

private theorem c20497 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [728,672] :=
  geometric cleanOptions good_p2_5 index indexed [728,672] (.polygon 268) (by decide +kernel) sol

private theorem c20747 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [728,692] :=
  geometric cleanOptions good_p2_5 index indexed [728,692] (.polygon 278) (by decide +kernel) sol

private theorem c20763 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,662] :=
  geometric cleanOptions good_p2_5 index indexed [672,662] (.polygon 282) (by decide +kernel) sol

private theorem c20786 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,660,693] :=
  geometric cleanOptions good_p2_5 index indexed [672,660,693] (.polygon 286) (by decide +kernel) sol

private theorem c29454 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [694,674,524,679] :=
  geometric cleanOptions good_p2_5 index indexed [694,674,524,679] (.polygon 333) (by decide +kernel) sol

private theorem c29606 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [668,518,468] :=
  geometric cleanOptions good_p2_5 index indexed [668,518,468] (.polygon 271) (by decide +kernel) sol

private theorem c29621 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [730,710,668] :=
  geometric cleanOptions good_p2_5 index indexed [730,710,668] (.polygon 303) (by decide +kernel) sol

private theorem c29622 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [710,538,468] :=
  geometric cleanOptions good_p2_5 index indexed [710,538,468] (.polygon 311) (by decide +kernel) sol

private theorem c29766 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [668,524,468] :=
  geometric cleanOptions good_p2_5 index indexed [668,524,468] (.polygon 279) (by decide +kernel) sol

private theorem c29767 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [708,538,468] :=
  geometric cleanOptions good_p2_5 index indexed [708,538,468] (.polygon 303) (by decide +kernel) sol

private theorem c32212 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [522,248,220,519] :=
  geometric cleanOptions good_p2_5 index indexed [522,248,220,519] (.polygon 201) (by decide +kernel) sol

private theorem c32855 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [730,596,522,232,527] :=
  geometric cleanOptions good_p2_5 index indexed [730,596,522,232,527] (.polygon 291) (by decide +kernel) sol

private theorem c33236 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [548,526,256,228,539] :=
  geometric cleanOptions good_p2_5 index indexed [548,526,256,228,539] (.polygon 223) (by decide +kernel) sol

private theorem c35323 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [730,596,538,244,232,519] :=
  geometric cleanOptions good_p2_5 index indexed [730,596,538,244,232,519] (.polygon 201) (by decide +kernel) sol

private theorem c50156 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [674,538,526,563] :=
  geometric cleanOptions good_p2_5 index indexed [674,538,526,563] (.polygon 187) (by decide +kernel) sol

private theorem c51526 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [674,542,518,468] :=
  geometric cleanOptions good_p2_5 index indexed [674,542,518,468] (.polygon 209) (by decide +kernel) sol

private theorem c51534 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,542,468,707] :=
  geometric cleanOptions good_p2_5 index indexed [692,542,468,707] (.polygon 331) (by decide +kernel) sol

private theorem c54651 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [542,518,244,232,527] :=
  geometric cleanOptions good_p2_5 index indexed [542,518,244,232,527] (.polygon 291) (by decide +kernel) sol

private theorem c67867 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,524,468,687] :=
  geometric cleanOptions good_p2_5 index indexed [672,524,468,687] (.polygon 327) (by decide +kernel) sol

private theorem c67868 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,538,524,468,707] :=
  geometric cleanOptions good_p2_5 index indexed [692,538,524,468,707] (.polygon 331) (by decide +kernel) sol

private theorem c79536 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [548,542,518,228,525] :=
  geometric cleanOptions good_p2_5 index indexed [548,542,518,228,525] (.polygon 259) (by decide +kernel) sol

private theorem c85117 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [596,522,256,220,731] :=
  geometric cleanOptions good_p2_5 index indexed [596,522,256,220,731] (.polygon 291) (by decide +kernel) sol

private theorem c85458 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [708,670,542] :=
  geometric cleanOptions good_p2_5 index indexed [708,670,542] (.polygon 271) (by decide +kernel) sol

private theorem c85471 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,540,468] :=
  geometric cleanOptions good_p2_5 index indexed [692,540,468] (.polygon 271) (by decide +kernel) sol

private theorem c85477 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,540,468,691] :=
  geometric cleanOptions good_p2_5 index indexed [672,540,468,691] (.polygon 327) (by decide +kernel) sol

private theorem c88046 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [730,694,518,468,667] :=
  geometric cleanOptions good_p2_5 index indexed [730,694,518,468,667] (.polygon 325) (by decide +kernel) sol

private theorem c88052 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [694,674,538,468] :=
  geometric cleanOptions good_p2_5 index indexed [694,674,538,468] (.polygon 279) (by decide +kernel) sol

private theorem c88478 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [694,674,522,468] :=
  geometric cleanOptions good_p2_5 index indexed [694,674,522,468] (.polygon 311) (by decide +kernel) sol

private theorem c91012 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [730,692,674] :=
  geometric cleanOptions good_p2_5 index indexed [730,692,674] (.polygon 293) (by decide +kernel) sol

private theorem c96808 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [674,540,518,467] :=
  geometric cleanOptions good_p2_5 index indexed [674,540,518,467] (.polygon 185) (by decide +kernel) sol

private theorem c97736 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [730,692,672,677] :=
  geometric cleanOptions good_p2_5 index indexed [730,692,672,677] (.polygon 333) (by decide +kernel) sol

private theorem c97907 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [672,538,526,563] :=
  geometric cleanOptions good_p2_5 index indexed [672,538,526,563] (.polygon 187) (by decide +kernel) sol

private theorem c98104 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [708,522,468] :=
  geometric cleanOptions good_p2_5 index indexed [708,522,468] (.polygon 303) (by decide +kernel) sol

private theorem c98115 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [670,522,468] :=
  geometric cleanOptions good_p2_5 index indexed [670,522,468] (.polygon 279) (by decide +kernel) sol

private theorem c101259 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [208] :=
  single_clause (excludes104 sol)

private theorem c101260 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [212] :=
  single_clause (excludes106 sol)

private theorem c101261 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [236] :=
  single_clause (excludes118 sol)

private theorem c101271 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [552] :=
  single_clause (excludes276 sol)

private theorem c101273 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [576] :=
  single_clause (excludes288 sol)

private theorem c101274 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [582] :=
  single_clause (excludes291 sol)

private theorem c101275 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [592] :=
  single_clause (excludes296 sol)

private theorem c101276 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [600] :=
  single_clause (excludes300 sol)

private theorem c101282 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [656] :=
  single_clause (excludes328 sol)

private theorem c101284 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [684] :=
  single_clause (excludes342 sol)

private theorem c101285 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [688] :=
  single_clause (excludes344 sol)

private theorem c101287 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [704] :=
  single_clause (excludes352 sol)

private theorem c101370 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,220] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t220 : ¬ BitRup.Lit (mask ids).testBit 220 := fun h => no ⟨220, by decide, h⟩
  have t213 : ¬ BitRup.Lit (mask ids).testBit 213 := opposite (k := 212) ((keep empty) (c101260 sol))
  have t237 : ¬ BitRup.Lit (mask ids).testBit 237 := opposite (k := 236) ((keep empty) (c101261 sol))
  have t155 : ¬ BitRup.Lit (mask ids).testBit 155 := opposite (k := 154) ((discard t468 (keep empty)) (c10853 sol))
  have t153 : ¬ BitRup.Lit (mask ids).testBit 153 := opposite (k := 152) ((discard t468 (keep empty)) (c11138 sol))
  have t187 : ¬ BitRup.Lit (mask ids).testBit 187 := opposite (k := 186) ((discard t468 (keep empty)) (c11430 sol))
  have t185 : ¬ BitRup.Lit (mask ids).testBit 185 := opposite (k := 184) ((discard t468 (keep empty)) (c11686 sol))
  have t215 : ¬ BitRup.Lit (mask ids).testBit 215 := opposite (k := 214) ((discard t468 (keep empty)) (c11964 sol))
  have t239 : ¬ BitRup.Lit (mask ids).testBit 239 := opposite (k := 238) ((discard t468 (keep empty)) (c12465 sol))
  have t243 : ¬ BitRup.Lit (mask ids).testBit 243 := opposite (k := 242) ((discard t468 (keep empty)) (c16621 sol))
  have t241 : ¬ BitRup.Lit (mask ids).testBit 241 := opposite (k := 240) ((discard t468 (keep empty)) (c16777 sol))
  have t517 : ¬ BitRup.Lit (mask ids).testBit 517 := opposite (k := 516) ((keep (discard t468 empty)) (c17706 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t247 : ¬ BitRup.Lit (mask ids).testBit 247 := opposite (k := 246) ((discard t468 (keep empty)) (c17966 sol))
  have t668 : ¬ BitRup.Lit (mask ids).testBit 668 := opposite (k := 669) ((discard t468 (discard t220 (keep empty))) (c18086 sol))
  have t251 : ¬ BitRup.Lit (mask ids).testBit 251 := opposite (k := 250) ((discard t468 (keep empty)) (c18687 sol))
  have t255 : ¬ BitRup.Lit (mask ids).testBit 255 := opposite (k := 254) ((discard t468 (keep empty)) (c18689 sol))
  have t259 : ¬ BitRup.Lit (mask ids).testBit 259 := opposite (k := 258) ((discard t468 (keep empty)) (c18691 sol))
  have t519 : ¬ BitRup.Lit (mask ids).testBit 519 := opposite (k := 518) ((discard t668 (keep (discard t468 empty))) (c29606 sol))
  have t525 : ¬ BitRup.Lit (mask ids).testBit 525 := opposite (k := 524) ((discard t668 (keep (discard t468 empty))) (c29766 sol))
  have t245 : ¬ BitRup.Lit (mask ids).testBit 245 := opposite (k := 244) ((keep (discard t220 empty)) (c1597 sol))
  have t253 : ¬ BitRup.Lit (mask ids).testBit 253 := opposite (k := 252) ((keep (discard t220 empty)) (c11996 sol))
  have t527 : ¬ BitRup.Lit (mask ids).testBit 527 := opposite (k := 526) ((discard t668 (keep empty)) (c17852 sol))
  have t522 : ¬ BitRup.Lit (mask ids).testBit 522 := opposite (k := 523) ((discard t517 (discard t519 (discard t521 (keep (discard t525 (discard t527 empty)))))) (c14 sol))
  have t249 : ¬ BitRup.Lit (mask ids).testBit 249 := opposite (k := 248) ((discard t522 (keep (discard t220 (discard t519 empty)))) (c32212 sol))
  have t256 : ¬ BitRup.Lit (mask ids).testBit 256 := opposite (k := 257) ((discard t153 (discard t155 (discard t185 (discard t187 (discard t213 (discard t215 (discard t237 (discard t239 (discard t241 (discard t243 (discard t245 (discard t247 (discard t249 (discard t251 (discard t253 (discard t255 (keep (discard t259 empty)))))))))))))))))) (c6 sol))
  have t596 : ¬ BitRup.Lit (mask ids).testBit 596 := opposite (k := 597) ((discard t256 (discard t220 (keep empty))) (c17945 sol))
  have t710 : ¬ BitRup.Lit (mask ids).testBit 710 := opposite (k := 711) ((discard t468 (discard t256 (keep empty))) (c18690 sol))
  have t730 : ¬ BitRup.Lit (mask ids).testBit 730 := opposite (k := 731) ((discard t596 (discard t522 (discard t256 (discard t220 (keep empty))))) (c85117 sol))
  exact (discard t730 (discard t710 (discard t668 empty))) (c29621 sol)

private theorem c101371 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,248] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t248 : ¬ BitRup.Lit (mask ids).testBit 248 := fun h => no ⟨248, by decide, h⟩
  have t209 : ¬ BitRup.Lit (mask ids).testBit 209 := opposite (k := 208) ((keep empty) (c101259 sol))
  have t213 : ¬ BitRup.Lit (mask ids).testBit 213 := opposite (k := 212) ((keep empty) (c101260 sol))
  have t577 : ¬ BitRup.Lit (mask ids).testBit 577 := opposite (k := 576) ((keep empty) (c101273 sol))
  have t685 : ¬ BitRup.Lit (mask ids).testBit 685 := opposite (k := 684) ((keep empty) (c101284 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t471 : ¬ BitRup.Lit (mask ids).testBit 471 := opposite (k := 470) ((keep (discard t468 empty)) (c4223 sol))
  have t485 : ¬ BitRup.Lit (mask ids).testBit 485 := opposite (k := 484) ((keep (discard t468 empty)) (c4433 sol))
  have t487 : ¬ BitRup.Lit (mask ids).testBit 487 := opposite (k := 486) ((keep (discard t468 empty)) (c4467 sol))
  have t489 : ¬ BitRup.Lit (mask ids).testBit 489 := opposite (k := 488) ((keep (discard t468 empty)) (c4502 sol))
  have t491 : ¬ BitRup.Lit (mask ids).testBit 491 := opposite (k := 490) ((keep (discard t468 empty)) (c4538 sol))
  have t579 : ¬ BitRup.Lit (mask ids).testBit 579 := opposite (k := 578) ((keep (discard t468 empty)) (c5306 sol))
  have t69 : ¬ BitRup.Lit (mask ids).testBit 69 := opposite (k := 68) ((discard t468 (keep empty)) (c8665 sol))
  have t71 : ¬ BitRup.Lit (mask ids).testBit 71 := opposite (k := 70) ((discard t468 (keep empty)) (c9337 sol))
  have t125 : ¬ BitRup.Lit (mask ids).testBit 125 := opposite (k := 124) ((discard t468 (keep empty)) (c9989 sol))
  have t127 : ¬ BitRup.Lit (mask ids).testBit 127 := opposite (k := 126) ((discard t468 (keep empty)) (c10611 sol))
  have t151 : ¬ BitRup.Lit (mask ids).testBit 151 := opposite (k := 150) ((discard t468 (keep empty)) (c10813 sol))
  have t149 : ¬ BitRup.Lit (mask ids).testBit 149 := opposite (k := 148) ((discard t468 (keep empty)) (c11098 sol))
  have t183 : ¬ BitRup.Lit (mask ids).testBit 183 := opposite (k := 182) ((discard t468 (keep empty)) (c11392 sol))
  have t181 : ¬ BitRup.Lit (mask ids).testBit 181 := opposite (k := 180) ((discard t468 (keep empty)) (c11648 sol))
  have t211 : ¬ BitRup.Lit (mask ids).testBit 211 := opposite (k := 210) ((discard t468 (keep empty)) (c11939 sol))
  have t215 : ¬ BitRup.Lit (mask ids).testBit 215 := opposite (k := 214) ((discard t468 (keep empty)) (c11964 sol))
  have t297 : ¬ BitRup.Lit (mask ids).testBit 297 := opposite (k := 296) ((discard t468 (keep empty)) (c13234 sol))
  have t299 : ¬ BitRup.Lit (mask ids).testBit 299 := opposite (k := 298) ((discard t468 (keep empty)) (c13750 sol))
  have t345 : ¬ BitRup.Lit (mask ids).testBit 345 := opposite (k := 344) ((discard t468 (keep empty)) (c14241 sol))
  have t347 : ¬ BitRup.Lit (mask ids).testBit 347 := opposite (k := 346) ((discard t468 (keep empty)) (c14703 sol))
  have t389 : ¬ BitRup.Lit (mask ids).testBit 389 := opposite (k := 388) ((discard t468 (keep empty)) (c15182 sol))
  have t391 : ¬ BitRup.Lit (mask ids).testBit 391 := opposite (k := 390) ((discard t468 (keep empty)) (c15622 sol))
  have t429 : ¬ BitRup.Lit (mask ids).testBit 429 := opposite (k := 428) ((discard t468 (keep empty)) (c16049 sol))
  have t431 : ¬ BitRup.Lit (mask ids).testBit 431 := opposite (k := 430) ((discard t468 (keep empty)) (c16443 sol))
  have t219 : ¬ BitRup.Lit (mask ids).testBit 219 := opposite (k := 218) ((discard t468 (keep empty)) (c16595 sol))
  have t217 : ¬ BitRup.Lit (mask ids).testBit 217 := opposite (k := 216) ((discard t468 (keep empty)) (c16751 sol))
  have t617 : ¬ BitRup.Lit (mask ids).testBit 617 := opposite (k := 616) ((keep (discard t468 empty)) (c17129 sol))
  have t619 : ¬ BitRup.Lit (mask ids).testBit 619 := opposite (k := 618) ((keep (discard t468 empty)) (c17130 sol))
  have t641 : ¬ BitRup.Lit (mask ids).testBit 641 := opposite (k := 640) ((keep (discard t468 empty)) (c17131 sol))
  have t643 : ¬ BitRup.Lit (mask ids).testBit 643 := opposite (k := 642) ((keep (discard t468 empty)) (c17132 sol))
  have t687 : ¬ BitRup.Lit (mask ids).testBit 687 := opposite (k := 686) ((keep (discard t468 empty)) (c17136 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t468 empty)) (c17141 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t468 empty)) (c17142 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t537 : ¬ BitRup.Lit (mask ids).testBit 537 := opposite (k := 536) ((keep (discard t468 empty)) (c17711 sol))
  have t223 : ¬ BitRup.Lit (mask ids).testBit 223 := opposite (k := 222) ((discard t468 (keep empty)) (c17947 sol))
  have t227 : ¬ BitRup.Lit (mask ids).testBit 227 := opposite (k := 226) ((discard t468 (keep empty)) (c18398 sol))
  have t231 : ¬ BitRup.Lit (mask ids).testBit 231 := opposite (k := 230) ((discard t468 (keep empty)) (c18400 sol))
  have t235 : ¬ BitRup.Lit (mask ids).testBit 235 := opposite (k := 234) ((discard t468 (keep empty)) (c18402 sol))
  have t708 : ¬ BitRup.Lit (mask ids).testBit 708 := opposite (k := 709) ((discard t468 (discard t248 (keep empty))) (c18686 sol))
  have t539 : ¬ BitRup.Lit (mask ids).testBit 539 := opposite (k := 538) ((discard t708 (keep (discard t468 empty))) (c29767 sol))
  have t523 : ¬ BitRup.Lit (mask ids).testBit 523 := opposite (k := 522) ((discard t708 (keep (discard t468 empty))) (c98104 sol))
  have t221 : ¬ BitRup.Lit (mask ids).testBit 221 := opposite (k := 220) ((discard t468 (keep empty)) (c101370 sol))
  have t225 : ¬ BitRup.Lit (mask ids).testBit 225 := opposite (k := 224) ((discard t248 (keep empty)) (c1630 sol))
  have t233 : ¬ BitRup.Lit (mask ids).testBit 233 := opposite (k := 232) ((discard t248 (keep empty)) (c12104 sol))
  have t693 : ¬ BitRup.Lit (mask ids).testBit 693 := opposite (k := 692) ((keep (discard t248 (discard t471 empty))) (c12774 sol))
  have t695 : ¬ BitRup.Lit (mask ids).testBit 695 := opposite (k := 694) ((keep (discard t248 (discard t489 empty))) (c12775 sol))
  have t228 : ¬ BitRup.Lit (mask ids).testBit 228 := opposite (k := 229) ((discard t149 (discard t151 (discard t181 (discard t183 (discard t209 (discard t211 (discard t213 (discard t215 (discard t217 (discard t219 (discard t221 (discard t223 (discard t225 (discard t227 (keep (discard t231 (discard t233 (discard t235 empty)))))))))))))))))) (c5 sol))
  have t669 : ¬ BitRup.Lit (mask ids).testBit 669 := opposite (k := 668) ((keep (discard t228 (discard t491 empty))) (c12354 sol))
  have t670 : ¬ BitRup.Lit (mask ids).testBit 670 := opposite (k := 671) ((discard t69 (discard t71 (discard t125 (discard t127 (discard t297 (discard t299 (discard t345 (discard t347 (discard t389 (discard t391 (discard t429 (discard t431 (discard t485 (discard t487 (discard t577 (discard t579 (discard t617 (discard t619 (discard t641 (discard t643 (discard t669 (keep (discard t685 (discard t687 (discard t689 (discard t691 (discard t693 (discard t695 (discard t697 (discard t699 empty)))))))))))))))))))))))))))))) (c24 sol))
  have t541 : ¬ BitRup.Lit (mask ids).testBit 541 := opposite (k := 540) ((discard t708 (keep empty)) (c17924 sol))
  have t543 : ¬ BitRup.Lit (mask ids).testBit 543 := opposite (k := 542) ((discard t708 (discard t670 (keep empty))) (c85458 sol))
  exact (discard t521 (discard t523 (discard t537 (discard t539 (discard t541 (discard t543 empty)))))) (c16 sol)

private theorem c101372 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,256] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t256 : ¬ BitRup.Lit (mask ids).testBit 256 := fun h => no ⟨256, by decide, h⟩
  have t209 : ¬ BitRup.Lit (mask ids).testBit 209 := opposite (k := 208) ((keep empty) (c101259 sol))
  have t213 : ¬ BitRup.Lit (mask ids).testBit 213 := opposite (k := 212) ((keep empty) (c101260 sol))
  have t577 : ¬ BitRup.Lit (mask ids).testBit 577 := opposite (k := 576) ((keep empty) (c101273 sol))
  have t593 : ¬ BitRup.Lit (mask ids).testBit 593 := opposite (k := 592) ((keep empty) (c101275 sol))
  have t601 : ¬ BitRup.Lit (mask ids).testBit 601 := opposite (k := 600) ((keep empty) (c101276 sol))
  have t685 : ¬ BitRup.Lit (mask ids).testBit 685 := opposite (k := 684) ((keep empty) (c101284 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t471 : ¬ BitRup.Lit (mask ids).testBit 471 := opposite (k := 470) ((keep (discard t468 empty)) (c4223 sol))
  have t485 : ¬ BitRup.Lit (mask ids).testBit 485 := opposite (k := 484) ((keep (discard t468 empty)) (c4433 sol))
  have t487 : ¬ BitRup.Lit (mask ids).testBit 487 := opposite (k := 486) ((keep (discard t468 empty)) (c4467 sol))
  have t489 : ¬ BitRup.Lit (mask ids).testBit 489 := opposite (k := 488) ((keep (discard t468 empty)) (c4502 sol))
  have t491 : ¬ BitRup.Lit (mask ids).testBit 491 := opposite (k := 490) ((keep (discard t468 empty)) (c4538 sol))
  have t579 : ¬ BitRup.Lit (mask ids).testBit 579 := opposite (k := 578) ((keep (discard t468 empty)) (c5306 sol))
  have t69 : ¬ BitRup.Lit (mask ids).testBit 69 := opposite (k := 68) ((discard t468 (keep empty)) (c8665 sol))
  have t71 : ¬ BitRup.Lit (mask ids).testBit 71 := opposite (k := 70) ((discard t468 (keep empty)) (c9337 sol))
  have t125 : ¬ BitRup.Lit (mask ids).testBit 125 := opposite (k := 124) ((discard t468 (keep empty)) (c9989 sol))
  have t127 : ¬ BitRup.Lit (mask ids).testBit 127 := opposite (k := 126) ((discard t468 (keep empty)) (c10611 sol))
  have t151 : ¬ BitRup.Lit (mask ids).testBit 151 := opposite (k := 150) ((discard t468 (keep empty)) (c10813 sol))
  have t149 : ¬ BitRup.Lit (mask ids).testBit 149 := opposite (k := 148) ((discard t468 (keep empty)) (c11098 sol))
  have t183 : ¬ BitRup.Lit (mask ids).testBit 183 := opposite (k := 182) ((discard t468 (keep empty)) (c11392 sol))
  have t181 : ¬ BitRup.Lit (mask ids).testBit 181 := opposite (k := 180) ((discard t468 (keep empty)) (c11648 sol))
  have t211 : ¬ BitRup.Lit (mask ids).testBit 211 := opposite (k := 210) ((discard t468 (keep empty)) (c11939 sol))
  have t215 : ¬ BitRup.Lit (mask ids).testBit 215 := opposite (k := 214) ((discard t468 (keep empty)) (c11964 sol))
  have t297 : ¬ BitRup.Lit (mask ids).testBit 297 := opposite (k := 296) ((discard t468 (keep empty)) (c13234 sol))
  have t299 : ¬ BitRup.Lit (mask ids).testBit 299 := opposite (k := 298) ((discard t468 (keep empty)) (c13750 sol))
  have t345 : ¬ BitRup.Lit (mask ids).testBit 345 := opposite (k := 344) ((discard t468 (keep empty)) (c14241 sol))
  have t347 : ¬ BitRup.Lit (mask ids).testBit 347 := opposite (k := 346) ((discard t468 (keep empty)) (c14703 sol))
  have t389 : ¬ BitRup.Lit (mask ids).testBit 389 := opposite (k := 388) ((discard t468 (keep empty)) (c15182 sol))
  have t391 : ¬ BitRup.Lit (mask ids).testBit 391 := opposite (k := 390) ((discard t468 (keep empty)) (c15622 sol))
  have t429 : ¬ BitRup.Lit (mask ids).testBit 429 := opposite (k := 428) ((discard t468 (keep empty)) (c16049 sol))
  have t431 : ¬ BitRup.Lit (mask ids).testBit 431 := opposite (k := 430) ((discard t468 (keep empty)) (c16443 sol))
  have t219 : ¬ BitRup.Lit (mask ids).testBit 219 := opposite (k := 218) ((discard t468 (keep empty)) (c16595 sol))
  have t217 : ¬ BitRup.Lit (mask ids).testBit 217 := opposite (k := 216) ((discard t468 (keep empty)) (c16751 sol))
  have t617 : ¬ BitRup.Lit (mask ids).testBit 617 := opposite (k := 616) ((keep (discard t468 empty)) (c17129 sol))
  have t619 : ¬ BitRup.Lit (mask ids).testBit 619 := opposite (k := 618) ((keep (discard t468 empty)) (c17130 sol))
  have t641 : ¬ BitRup.Lit (mask ids).testBit 641 := opposite (k := 640) ((keep (discard t468 empty)) (c17131 sol))
  have t643 : ¬ BitRup.Lit (mask ids).testBit 643 := opposite (k := 642) ((keep (discard t468 empty)) (c17132 sol))
  have t687 : ¬ BitRup.Lit (mask ids).testBit 687 := opposite (k := 686) ((keep (discard t468 empty)) (c17136 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t468 empty)) (c17141 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t468 empty)) (c17142 sol))
  have t517 : ¬ BitRup.Lit (mask ids).testBit 517 := opposite (k := 516) ((keep (discard t468 empty)) (c17706 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t537 : ¬ BitRup.Lit (mask ids).testBit 537 := opposite (k := 536) ((keep (discard t468 empty)) (c17711 sol))
  have t223 : ¬ BitRup.Lit (mask ids).testBit 223 := opposite (k := 222) ((discard t468 (keep empty)) (c17947 sol))
  have t227 : ¬ BitRup.Lit (mask ids).testBit 227 := opposite (k := 226) ((discard t468 (keep empty)) (c18398 sol))
  have t231 : ¬ BitRup.Lit (mask ids).testBit 231 := opposite (k := 230) ((discard t468 (keep empty)) (c18400 sol))
  have t235 : ¬ BitRup.Lit (mask ids).testBit 235 := opposite (k := 234) ((discard t468 (keep empty)) (c18402 sol))
  have t251 : ¬ BitRup.Lit (mask ids).testBit 251 := opposite (k := 250) ((discard t468 (keep empty)) (c18687 sol))
  have t710 : ¬ BitRup.Lit (mask ids).testBit 710 := opposite (k := 711) ((discard t468 (discard t256 (keep empty))) (c18690 sol))
  have t539 : ¬ BitRup.Lit (mask ids).testBit 539 := opposite (k := 538) ((discard t710 (keep (discard t468 empty))) (c29622 sol))
  have t221 : ¬ BitRup.Lit (mask ids).testBit 221 := opposite (k := 220) ((discard t468 (keep empty)) (c101370 sol))
  have t249 : ¬ BitRup.Lit (mask ids).testBit 249 := opposite (k := 248) ((discard t468 (keep empty)) (c101371 sol))
  have t233 : ¬ BitRup.Lit (mask ids).testBit 233 := opposite (k := 232) ((discard t256 (keep empty)) (c1708 sol))
  have t603 : ¬ BitRup.Lit (mask ids).testBit 603 := opposite (k := 602) ((keep (discard t256 empty)) (c5682 sol))
  have t165 : ¬ BitRup.Lit (mask ids).testBit 165 := opposite (k := 164) ((discard t256 (keep (discard t181 empty))) (c10928 sol))
  have t167 : ¬ BitRup.Lit (mask ids).testBit 167 := opposite (k := 166) ((discard t256 (keep (discard t217 empty))) (c11251 sol))
  have t197 : ¬ BitRup.Lit (mask ids).testBit 197 := opposite (k := 196) ((discard t256 (keep (discard t149 empty))) (c11499 sol))
  have t199 : ¬ BitRup.Lit (mask ids).testBit 199 := opposite (k := 198) ((discard t256 (keep (discard t219 empty))) (c11792 sol))
  have t225 : ¬ BitRup.Lit (mask ids).testBit 225 := opposite (k := 224) ((discard t256 (keep empty)) (c12032 sol))
  have t453 : ¬ BitRup.Lit (mask ids).testBit 453 := opposite (k := 452) ((keep (discard t256 (discard t151 empty))) (c12599 sol))
  have t455 : ¬ BitRup.Lit (mask ids).testBit 455 := opposite (k := 454) ((keep (discard t256 (discard t183 empty))) (c12600 sol))
  have t551 : ¬ BitRup.Lit (mask ids).testBit 551 := opposite (k := 550) ((keep (discard t256 empty)) (c12602 sol))
  have t595 : ¬ BitRup.Lit (mask ids).testBit 595 := opposite (k := 594) ((keep (discard t256 empty)) (c12604 sol))
  have t597 : ¬ BitRup.Lit (mask ids).testBit 597 := opposite (k := 596) ((keep (discard t256 (discard t221 empty))) (c12605 sol))
  have t599 : ¬ BitRup.Lit (mask ids).testBit 599 := opposite (k := 598) ((keep (discard t256 empty)) (c12606 sol))
  have t693 : ¬ BitRup.Lit (mask ids).testBit 693 := opposite (k := 692) ((keep (discard t256 (discard t489 empty))) (c12842 sol))
  have t695 : ¬ BitRup.Lit (mask ids).testBit 695 := opposite (k := 694) ((keep (discard t256 (discard t471 empty))) (c12843 sol))
  have t228 : ¬ BitRup.Lit (mask ids).testBit 228 := opposite (k := 229) ((discard t149 (discard t151 (discard t181 (discard t183 (discard t209 (discard t211 (discard t213 (discard t215 (discard t217 (discard t219 (discard t221 (discard t223 (discard t225 (discard t227 (keep (discard t231 (discard t233 (discard t235 empty)))))))))))))))))) (c5 sol))
  have t548 : ¬ BitRup.Lit (mask ids).testBit 548 := opposite (k := 549) ((discard t165 (discard t167 (discard t197 (discard t199 (discard t225 (discard t227 (discard t249 (discard t251 (discard t453 (discard t455 (keep (discard t551 (discard t593 (discard t595 (discard t597 (discard t599 (discard t601 (discard t603 empty)))))))))))))))))) (c19 sol))
  have t669 : ¬ BitRup.Lit (mask ids).testBit 669 := opposite (k := 668) ((keep (discard t228 (discard t491 empty))) (c12354 sol))
  have t670 : ¬ BitRup.Lit (mask ids).testBit 670 := opposite (k := 671) ((discard t69 (discard t71 (discard t125 (discard t127 (discard t297 (discard t299 (discard t345 (discard t347 (discard t389 (discard t391 (discard t429 (discard t431 (discard t485 (discard t487 (discard t577 (discard t579 (discard t617 (discard t619 (discard t641 (discard t643 (discard t669 (keep (discard t685 (discard t687 (discard t689 (discard t691 (discard t693 (discard t695 (discard t697 (discard t699 empty)))))))))))))))))))))))))))))) (c24 sol))
  have t541 : ¬ BitRup.Lit (mask ids).testBit 541 := opposite (k := 540) ((discard t710 (keep empty)) (c17925 sol))
  have t527 : ¬ BitRup.Lit (mask ids).testBit 527 := opposite (k := 526) ((discard t548 (keep (discard t256 (discard t228 (discard t539 empty))))) (c33236 sol))
  have t523 : ¬ BitRup.Lit (mask ids).testBit 523 := opposite (k := 522) ((discard t670 (keep (discard t468 empty))) (c98115 sol))
  have t542 : ¬ BitRup.Lit (mask ids).testBit 542 := opposite (k := 543) ((discard t521 (discard t523 (discard t537 (discard t539 (discard t541 (keep empty)))))) (c16 sol))
  have t525 : ¬ BitRup.Lit (mask ids).testBit 525 := opposite (k := 524) ((discard t542 (keep empty)) (c4849 sol))
  have t519 : ¬ BitRup.Lit (mask ids).testBit 519 := opposite (k := 518) ((discard t548 (discard t542 (keep (discard t228 (discard t525 empty))))) (c79536 sol))
  exact (discard t517 (discard t519 (discard t521 (discard t523 (discard t525 (discard t527 empty)))))) (c14 sol)

private theorem c101373 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,524] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t524 : ¬ BitRup.Lit (mask ids).testBit 524 := fun h => no ⟨524, by decide, h⟩
  have t213 : ¬ BitRup.Lit (mask ids).testBit 213 := opposite (k := 212) ((keep empty) (c101260 sol))
  have t237 : ¬ BitRup.Lit (mask ids).testBit 237 := opposite (k := 236) ((keep empty) (c101261 sol))
  have t577 : ¬ BitRup.Lit (mask ids).testBit 577 := opposite (k := 576) ((keep empty) (c101273 sol))
  have t685 : ¬ BitRup.Lit (mask ids).testBit 685 := opposite (k := 684) ((keep empty) (c101284 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t471 : ¬ BitRup.Lit (mask ids).testBit 471 := opposite (k := 470) ((keep (discard t468 empty)) (c4223 sol))
  have t485 : ¬ BitRup.Lit (mask ids).testBit 485 := opposite (k := 484) ((keep (discard t468 empty)) (c4433 sol))
  have t487 : ¬ BitRup.Lit (mask ids).testBit 487 := opposite (k := 486) ((keep (discard t468 empty)) (c4467 sol))
  have t579 : ¬ BitRup.Lit (mask ids).testBit 579 := opposite (k := 578) ((keep (discard t468 empty)) (c5306 sol))
  have t69 : ¬ BitRup.Lit (mask ids).testBit 69 := opposite (k := 68) ((discard t468 (keep empty)) (c8665 sol))
  have t71 : ¬ BitRup.Lit (mask ids).testBit 71 := opposite (k := 70) ((discard t468 (keep empty)) (c9337 sol))
  have t125 : ¬ BitRup.Lit (mask ids).testBit 125 := opposite (k := 124) ((discard t468 (keep empty)) (c9989 sol))
  have t127 : ¬ BitRup.Lit (mask ids).testBit 127 := opposite (k := 126) ((discard t468 (keep empty)) (c10611 sol))
  have t155 : ¬ BitRup.Lit (mask ids).testBit 155 := opposite (k := 154) ((discard t468 (keep empty)) (c10853 sol))
  have t153 : ¬ BitRup.Lit (mask ids).testBit 153 := opposite (k := 152) ((discard t468 (keep empty)) (c11138 sol))
  have t187 : ¬ BitRup.Lit (mask ids).testBit 187 := opposite (k := 186) ((discard t468 (keep empty)) (c11430 sol))
  have t185 : ¬ BitRup.Lit (mask ids).testBit 185 := opposite (k := 184) ((discard t468 (keep empty)) (c11686 sol))
  have t215 : ¬ BitRup.Lit (mask ids).testBit 215 := opposite (k := 214) ((discard t468 (keep empty)) (c11964 sol))
  have t239 : ¬ BitRup.Lit (mask ids).testBit 239 := opposite (k := 238) ((discard t468 (keep empty)) (c12465 sol))
  have t297 : ¬ BitRup.Lit (mask ids).testBit 297 := opposite (k := 296) ((discard t468 (keep empty)) (c13234 sol))
  have t299 : ¬ BitRup.Lit (mask ids).testBit 299 := opposite (k := 298) ((discard t468 (keep empty)) (c13750 sol))
  have t345 : ¬ BitRup.Lit (mask ids).testBit 345 := opposite (k := 344) ((discard t468 (keep empty)) (c14241 sol))
  have t347 : ¬ BitRup.Lit (mask ids).testBit 347 := opposite (k := 346) ((discard t468 (keep empty)) (c14703 sol))
  have t389 : ¬ BitRup.Lit (mask ids).testBit 389 := opposite (k := 388) ((discard t468 (keep empty)) (c15182 sol))
  have t391 : ¬ BitRup.Lit (mask ids).testBit 391 := opposite (k := 390) ((discard t468 (keep empty)) (c15622 sol))
  have t429 : ¬ BitRup.Lit (mask ids).testBit 429 := opposite (k := 428) ((discard t468 (keep empty)) (c16049 sol))
  have t431 : ¬ BitRup.Lit (mask ids).testBit 431 := opposite (k := 430) ((discard t468 (keep empty)) (c16443 sol))
  have t243 : ¬ BitRup.Lit (mask ids).testBit 243 := opposite (k := 242) ((discard t468 (keep empty)) (c16621 sol))
  have t241 : ¬ BitRup.Lit (mask ids).testBit 241 := opposite (k := 240) ((discard t468 (keep empty)) (c16777 sol))
  have t617 : ¬ BitRup.Lit (mask ids).testBit 617 := opposite (k := 616) ((keep (discard t468 empty)) (c17129 sol))
  have t619 : ¬ BitRup.Lit (mask ids).testBit 619 := opposite (k := 618) ((keep (discard t468 empty)) (c17130 sol))
  have t641 : ¬ BitRup.Lit (mask ids).testBit 641 := opposite (k := 640) ((keep (discard t468 empty)) (c17131 sol))
  have t643 : ¬ BitRup.Lit (mask ids).testBit 643 := opposite (k := 642) ((keep (discard t468 empty)) (c17132 sol))
  have t687 : ¬ BitRup.Lit (mask ids).testBit 687 := opposite (k := 686) ((keep (discard t468 empty)) (c17136 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t468 empty)) (c17141 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t468 empty)) (c17142 sol))
  have t707 : ¬ BitRup.Lit (mask ids).testBit 707 := opposite (k := 706) ((keep (discard t468 empty)) (c17544 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t537 : ¬ BitRup.Lit (mask ids).testBit 537 := opposite (k := 536) ((keep (discard t468 empty)) (c17711 sol))
  have t247 : ¬ BitRup.Lit (mask ids).testBit 247 := opposite (k := 246) ((discard t468 (keep empty)) (c17966 sol))
  have t251 : ¬ BitRup.Lit (mask ids).testBit 251 := opposite (k := 250) ((discard t468 (keep empty)) (c18687 sol))
  have t255 : ¬ BitRup.Lit (mask ids).testBit 255 := opposite (k := 254) ((discard t468 (keep empty)) (c18689 sol))
  have t259 : ¬ BitRup.Lit (mask ids).testBit 259 := opposite (k := 258) ((discard t468 (keep empty)) (c18691 sol))
  have t669 : ¬ BitRup.Lit (mask ids).testBit 669 := opposite (k := 668) ((keep (discard t524 (discard t468 empty))) (c29766 sol))
  have t673 : ¬ BitRup.Lit (mask ids).testBit 673 := opposite (k := 672) ((keep (discard t524 (discard t468 (discard t687 empty)))) (c67867 sol))
  have t249 : ¬ BitRup.Lit (mask ids).testBit 249 := opposite (k := 248) ((discard t468 (keep empty)) (c101371 sol))
  have t257 : ¬ BitRup.Lit (mask ids).testBit 257 := opposite (k := 256) ((discard t468 (keep empty)) (c101372 sol))
  have t523 : ¬ BitRup.Lit (mask ids).testBit 523 := opposite (k := 522) ((discard t524 (keep empty)) (c4792 sol))
  have t541 : ¬ BitRup.Lit (mask ids).testBit 541 := opposite (k := 540) ((keep (discard t524 empty)) (c4843 sol))
  have t543 : ¬ BitRup.Lit (mask ids).testBit 543 := opposite (k := 542) ((keep (discard t524 empty)) (c4849 sol))
  have t538 : ¬ BitRup.Lit (mask ids).testBit 538 := opposite (k := 539) ((discard t521 (discard t523 (discard t537 (keep (discard t541 (discard t543 empty)))))) (c16 sol))
  have t245 : ¬ BitRup.Lit (mask ids).testBit 245 := opposite (k := 244) ((discard t468 (keep (discard t673 empty))) (c18105 sol))
  have t252 : ¬ BitRup.Lit (mask ids).testBit 252 := opposite (k := 253) ((discard t153 (discard t155 (discard t185 (discard t187 (discard t213 (discard t215 (discard t237 (discard t239 (discard t241 (discard t243 (discard t245 (discard t247 (discard t249 (discard t251 (keep (discard t255 (discard t257 (discard t259 empty)))))))))))))))))) (c6 sol))
  have t693 : ¬ BitRup.Lit (mask ids).testBit 693 := opposite (k := 692) ((keep (discard t538 (discard t524 (discard t468 (discard t707 empty))))) (c67868 sol))
  have t671 : ¬ BitRup.Lit (mask ids).testBit 671 := opposite (k := 670) ((keep (discard t252 (discard t471 empty))) (c12809 sol))
  have t679 : ¬ BitRup.Lit (mask ids).testBit 679 := opposite (k := 678) ((keep (discard t252 empty)) (c12813 sol))
  have t674 : ¬ BitRup.Lit (mask ids).testBit 674 := opposite (k := 675) ((discard t468 (discard t252 (keep empty))) (c18688 sol))
  have t694 : ¬ BitRup.Lit (mask ids).testBit 694 := opposite (k := 695) ((discard t69 (discard t71 (discard t125 (discard t127 (discard t297 (discard t299 (discard t345 (discard t347 (discard t389 (discard t391 (discard t429 (discard t431 (discard t485 (discard t487 (discard t577 (discard t579 (discard t617 (discard t619 (discard t641 (discard t643 (discard t669 (discard t671 (discard t685 (discard t687 (discard t689 (discard t691 (discard t693 (keep (discard t697 (discard t699 empty)))))))))))))))))))))))))))))) (c24 sol))
  exact (discard t694 (discard t674 (discard t524 (discard t679 empty)))) (c29454 sol)

private theorem c101374 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,526] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t526 : ¬ BitRup.Lit (mask ids).testBit 526 := fun h => no ⟨526, by decide, h⟩
  have t583 : ¬ BitRup.Lit (mask ids).testBit 583 := opposite (k := 582) ((keep empty) (c101274 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t705 : ¬ BitRup.Lit (mask ids).testBit 705 := opposite (k := 704) ((keep empty) (c101287 sol))
  have t489 : ¬ BitRup.Lit (mask ids).testBit 489 := opposite (k := 488) ((keep (discard t468 empty)) (c4502 sol))
  have t491 : ¬ BitRup.Lit (mask ids).testBit 491 := opposite (k := 490) ((keep (discard t468 empty)) (c4538 sol))
  have t563 : ¬ BitRup.Lit (mask ids).testBit 563 := opposite (k := 562) ((keep (discard t468 empty)) (c5048 sol))
  have t581 : ¬ BitRup.Lit (mask ids).testBit 581 := opposite (k := 580) ((keep (discard t468 empty)) (c5343 sol))
  have t73 : ¬ BitRup.Lit (mask ids).testBit 73 := opposite (k := 72) ((discard t468 (keep empty)) (c8717 sol))
  have t75 : ¬ BitRup.Lit (mask ids).testBit 75 := opposite (k := 74) ((discard t468 (keep empty)) (c9385 sol))
  have t129 : ¬ BitRup.Lit (mask ids).testBit 129 := opposite (k := 128) ((discard t468 (keep empty)) (c10037 sol))
  have t131 : ¬ BitRup.Lit (mask ids).testBit 131 := opposite (k := 130) ((discard t468 (keep empty)) (c10655 sol))
  have t301 : ¬ BitRup.Lit (mask ids).testBit 301 := opposite (k := 300) ((discard t468 (keep empty)) (c13278 sol))
  have t303 : ¬ BitRup.Lit (mask ids).testBit 303 := opposite (k := 302) ((discard t468 (keep empty)) (c13790 sol))
  have t349 : ¬ BitRup.Lit (mask ids).testBit 349 := opposite (k := 348) ((discard t468 (keep empty)) (c14281 sol))
  have t351 : ¬ BitRup.Lit (mask ids).testBit 351 := opposite (k := 350) ((discard t468 (keep empty)) (c14739 sol))
  have t393 : ¬ BitRup.Lit (mask ids).testBit 393 := opposite (k := 392) ((discard t468 (keep empty)) (c15218 sol))
  have t395 : ¬ BitRup.Lit (mask ids).testBit 395 := opposite (k := 394) ((discard t468 (keep empty)) (c15654 sol))
  have t433 : ¬ BitRup.Lit (mask ids).testBit 433 := opposite (k := 432) ((discard t468 (keep empty)) (c16081 sol))
  have t435 : ¬ BitRup.Lit (mask ids).testBit 435 := opposite (k := 434) ((discard t468 (keep empty)) (c16471 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t621 : ¬ BitRup.Lit (mask ids).testBit 621 := opposite (k := 620) ((keep (discard t468 empty)) (c17537 sol))
  have t623 : ¬ BitRup.Lit (mask ids).testBit 623 := opposite (k := 622) ((keep (discard t468 empty)) (c17538 sol))
  have t645 : ¬ BitRup.Lit (mask ids).testBit 645 := opposite (k := 644) ((keep (discard t468 empty)) (c17539 sol))
  have t647 : ¬ BitRup.Lit (mask ids).testBit 647 := opposite (k := 646) ((keep (discard t468 empty)) (c17540 sol))
  have t707 : ¬ BitRup.Lit (mask ids).testBit 707 := opposite (k := 706) ((keep (discard t468 empty)) (c17544 sol))
  have t713 : ¬ BitRup.Lit (mask ids).testBit 713 := opposite (k := 712) ((keep (discard t468 empty)) (c17547 sol))
  have t715 : ¬ BitRup.Lit (mask ids).testBit 715 := opposite (k := 714) ((keep (discard t468 empty)) (c17548 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t537 : ¬ BitRup.Lit (mask ids).testBit 537 := opposite (k := 536) ((keep (discard t468 empty)) (c17711 sol))
  have t249 : ¬ BitRup.Lit (mask ids).testBit 249 := opposite (k := 248) ((discard t468 (keep empty)) (c101371 sol))
  have t257 : ¬ BitRup.Lit (mask ids).testBit 257 := opposite (k := 256) ((discard t468 (keep empty)) (c101372 sol))
  have t523 : ¬ BitRup.Lit (mask ids).testBit 523 := opposite (k := 522) ((discard t526 (keep empty)) (c4796 sol))
  have t541 : ¬ BitRup.Lit (mask ids).testBit 541 := opposite (k := 540) ((keep (discard t526 empty)) (c4844 sol))
  have t543 : ¬ BitRup.Lit (mask ids).testBit 543 := opposite (k := 542) ((keep (discard t526 empty)) (c4850 sol))
  have t538 : ¬ BitRup.Lit (mask ids).testBit 538 := opposite (k := 539) ((discard t521 (discard t523 (discard t537 (keep (discard t541 (discard t543 empty)))))) (c16 sol))
  have t709 : ¬ BitRup.Lit (mask ids).testBit 709 := opposite (k := 708) ((keep (discard t468 (discard t249 empty))) (c17545 sol))
  have t711 : ¬ BitRup.Lit (mask ids).testBit 711 := opposite (k := 710) ((keep (discard t468 (discard t257 empty))) (c17546 sol))
  have t675 : ¬ BitRup.Lit (mask ids).testBit 675 := opposite (k := 674) ((keep (discard t538 (discard t526 (discard t563 empty)))) (c50156 sol))
  have t673 : ¬ BitRup.Lit (mask ids).testBit 673 := opposite (k := 672) ((keep (discard t538 (discard t526 (discard t563 empty)))) (c97907 sol))
  exact (discard t73 (discard t75 (discard t129 (discard t131 (discard t301 (discard t303 (discard t349 (discard t351 (discard t393 (discard t395 (discard t433 (discard t435 (discard t489 (discard t491 (discard t581 (discard t583 (discard t621 (discard t623 (discard t645 (discard t647 (discard t673 (discard t675 (discard t689 (discard t691 (discard t705 (discard t707 (discard t709 (discard t711 (discard t713 (discard t715 empty)))))))))))))))))))))))))))))) (c26 sol)

private theorem c101375 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,540] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t540 : ¬ BitRup.Lit (mask ids).testBit 540 := fun h => no ⟨540, by decide, h⟩
  have t583 : ¬ BitRup.Lit (mask ids).testBit 583 := opposite (k := 582) ((keep empty) (c101274 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t705 : ¬ BitRup.Lit (mask ids).testBit 705 := opposite (k := 704) ((keep empty) (c101287 sol))
  have t467 : ¬ BitRup.Lit (mask ids).testBit 467 := opposite (k := 466) ((discard t468 (keep empty)) (c4196 sol))
  have t489 : ¬ BitRup.Lit (mask ids).testBit 489 := opposite (k := 488) ((keep (discard t468 empty)) (c4502 sol))
  have t491 : ¬ BitRup.Lit (mask ids).testBit 491 := opposite (k := 490) ((keep (discard t468 empty)) (c4538 sol))
  have t581 : ¬ BitRup.Lit (mask ids).testBit 581 := opposite (k := 580) ((keep (discard t468 empty)) (c5343 sol))
  have t73 : ¬ BitRup.Lit (mask ids).testBit 73 := opposite (k := 72) ((discard t468 (keep empty)) (c8717 sol))
  have t75 : ¬ BitRup.Lit (mask ids).testBit 75 := opposite (k := 74) ((discard t468 (keep empty)) (c9385 sol))
  have t129 : ¬ BitRup.Lit (mask ids).testBit 129 := opposite (k := 128) ((discard t468 (keep empty)) (c10037 sol))
  have t131 : ¬ BitRup.Lit (mask ids).testBit 131 := opposite (k := 130) ((discard t468 (keep empty)) (c10655 sol))
  have t301 : ¬ BitRup.Lit (mask ids).testBit 301 := opposite (k := 300) ((discard t468 (keep empty)) (c13278 sol))
  have t303 : ¬ BitRup.Lit (mask ids).testBit 303 := opposite (k := 302) ((discard t468 (keep empty)) (c13790 sol))
  have t349 : ¬ BitRup.Lit (mask ids).testBit 349 := opposite (k := 348) ((discard t468 (keep empty)) (c14281 sol))
  have t351 : ¬ BitRup.Lit (mask ids).testBit 351 := opposite (k := 350) ((discard t468 (keep empty)) (c14739 sol))
  have t393 : ¬ BitRup.Lit (mask ids).testBit 393 := opposite (k := 392) ((discard t468 (keep empty)) (c15218 sol))
  have t395 : ¬ BitRup.Lit (mask ids).testBit 395 := opposite (k := 394) ((discard t468 (keep empty)) (c15654 sol))
  have t433 : ¬ BitRup.Lit (mask ids).testBit 433 := opposite (k := 432) ((discard t468 (keep empty)) (c16081 sol))
  have t435 : ¬ BitRup.Lit (mask ids).testBit 435 := opposite (k := 434) ((discard t468 (keep empty)) (c16471 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t621 : ¬ BitRup.Lit (mask ids).testBit 621 := opposite (k := 620) ((keep (discard t468 empty)) (c17537 sol))
  have t623 : ¬ BitRup.Lit (mask ids).testBit 623 := opposite (k := 622) ((keep (discard t468 empty)) (c17538 sol))
  have t645 : ¬ BitRup.Lit (mask ids).testBit 645 := opposite (k := 644) ((keep (discard t468 empty)) (c17539 sol))
  have t647 : ¬ BitRup.Lit (mask ids).testBit 647 := opposite (k := 646) ((keep (discard t468 empty)) (c17540 sol))
  have t707 : ¬ BitRup.Lit (mask ids).testBit 707 := opposite (k := 706) ((keep (discard t468 empty)) (c17544 sol))
  have t713 : ¬ BitRup.Lit (mask ids).testBit 713 := opposite (k := 712) ((keep (discard t468 empty)) (c17547 sol))
  have t715 : ¬ BitRup.Lit (mask ids).testBit 715 := opposite (k := 714) ((keep (discard t468 empty)) (c17548 sol))
  have t517 : ¬ BitRup.Lit (mask ids).testBit 517 := opposite (k := 516) ((keep (discard t468 empty)) (c17706 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t673 : ¬ BitRup.Lit (mask ids).testBit 673 := opposite (k := 672) ((keep (discard t540 (discard t468 (discard t691 empty)))) (c85477 sol))
  have t525 : ¬ BitRup.Lit (mask ids).testBit 525 := opposite (k := 524) ((discard t468 (keep empty)) (c101373 sol))
  have t527 : ¬ BitRup.Lit (mask ids).testBit 527 := opposite (k := 526) ((discard t468 (keep empty)) (c101374 sol))
  have t523 : ¬ BitRup.Lit (mask ids).testBit 523 := opposite (k := 522) ((discard t540 (keep empty)) (c4842 sol))
  have t709 : ¬ BitRup.Lit (mask ids).testBit 709 := opposite (k := 708) ((keep (discard t540 empty)) (c17924 sol))
  have t711 : ¬ BitRup.Lit (mask ids).testBit 711 := opposite (k := 710) ((keep (discard t540 empty)) (c17925 sol))
  have t674 : ¬ BitRup.Lit (mask ids).testBit 674 := opposite (k := 675) ((discard t73 (discard t75 (discard t129 (discard t131 (discard t301 (discard t303 (discard t349 (discard t351 (discard t393 (discard t395 (discard t433 (discard t435 (discard t489 (discard t491 (discard t581 (discard t583 (discard t621 (discard t623 (discard t645 (discard t647 (discard t673 (keep (discard t689 (discard t691 (discard t705 (discard t707 (discard t709 (discard t711 (discard t713 (discard t715 empty)))))))))))))))))))))))))))))) (c26 sol))
  have t519 : ¬ BitRup.Lit (mask ids).testBit 519 := opposite (k := 518) ((discard t674 (discard t540 (keep (discard t467 empty)))) (c96808 sol))
  exact (discard t517 (discard t519 (discard t521 (discard t523 (discard t525 (discard t527 empty)))))) (c14 sol)

private theorem c101376 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,542] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t542 : ¬ BitRup.Lit (mask ids).testBit 542 := fun h => no ⟨542, by decide, h⟩
  have t209 : ¬ BitRup.Lit (mask ids).testBit 209 := opposite (k := 208) ((keep empty) (c101259 sol))
  have t213 : ¬ BitRup.Lit (mask ids).testBit 213 := opposite (k := 212) ((keep empty) (c101260 sol))
  have t583 : ¬ BitRup.Lit (mask ids).testBit 583 := opposite (k := 582) ((keep empty) (c101274 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t705 : ¬ BitRup.Lit (mask ids).testBit 705 := opposite (k := 704) ((keep empty) (c101287 sol))
  have t487 : ¬ BitRup.Lit (mask ids).testBit 487 := opposite (k := 486) ((keep (discard t468 empty)) (c4467 sol))
  have t489 : ¬ BitRup.Lit (mask ids).testBit 489 := opposite (k := 488) ((keep (discard t468 empty)) (c4502 sol))
  have t491 : ¬ BitRup.Lit (mask ids).testBit 491 := opposite (k := 490) ((keep (discard t468 empty)) (c4538 sol))
  have t581 : ¬ BitRup.Lit (mask ids).testBit 581 := opposite (k := 580) ((keep (discard t468 empty)) (c5343 sol))
  have t73 : ¬ BitRup.Lit (mask ids).testBit 73 := opposite (k := 72) ((discard t468 (keep empty)) (c8717 sol))
  have t75 : ¬ BitRup.Lit (mask ids).testBit 75 := opposite (k := 74) ((discard t468 (keep empty)) (c9385 sol))
  have t129 : ¬ BitRup.Lit (mask ids).testBit 129 := opposite (k := 128) ((discard t468 (keep empty)) (c10037 sol))
  have t131 : ¬ BitRup.Lit (mask ids).testBit 131 := opposite (k := 130) ((discard t468 (keep empty)) (c10655 sol))
  have t151 : ¬ BitRup.Lit (mask ids).testBit 151 := opposite (k := 150) ((discard t468 (keep empty)) (c10813 sol))
  have t149 : ¬ BitRup.Lit (mask ids).testBit 149 := opposite (k := 148) ((discard t468 (keep empty)) (c11098 sol))
  have t183 : ¬ BitRup.Lit (mask ids).testBit 183 := opposite (k := 182) ((discard t468 (keep empty)) (c11392 sol))
  have t181 : ¬ BitRup.Lit (mask ids).testBit 181 := opposite (k := 180) ((discard t468 (keep empty)) (c11648 sol))
  have t211 : ¬ BitRup.Lit (mask ids).testBit 211 := opposite (k := 210) ((discard t468 (keep empty)) (c11939 sol))
  have t215 : ¬ BitRup.Lit (mask ids).testBit 215 := opposite (k := 214) ((discard t468 (keep empty)) (c11964 sol))
  have t301 : ¬ BitRup.Lit (mask ids).testBit 301 := opposite (k := 300) ((discard t468 (keep empty)) (c13278 sol))
  have t303 : ¬ BitRup.Lit (mask ids).testBit 303 := opposite (k := 302) ((discard t468 (keep empty)) (c13790 sol))
  have t349 : ¬ BitRup.Lit (mask ids).testBit 349 := opposite (k := 348) ((discard t468 (keep empty)) (c14281 sol))
  have t351 : ¬ BitRup.Lit (mask ids).testBit 351 := opposite (k := 350) ((discard t468 (keep empty)) (c14739 sol))
  have t393 : ¬ BitRup.Lit (mask ids).testBit 393 := opposite (k := 392) ((discard t468 (keep empty)) (c15218 sol))
  have t395 : ¬ BitRup.Lit (mask ids).testBit 395 := opposite (k := 394) ((discard t468 (keep empty)) (c15654 sol))
  have t433 : ¬ BitRup.Lit (mask ids).testBit 433 := opposite (k := 432) ((discard t468 (keep empty)) (c16081 sol))
  have t435 : ¬ BitRup.Lit (mask ids).testBit 435 := opposite (k := 434) ((discard t468 (keep empty)) (c16471 sol))
  have t219 : ¬ BitRup.Lit (mask ids).testBit 219 := opposite (k := 218) ((discard t468 (keep empty)) (c16595 sol))
  have t217 : ¬ BitRup.Lit (mask ids).testBit 217 := opposite (k := 216) ((discard t468 (keep empty)) (c16751 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t621 : ¬ BitRup.Lit (mask ids).testBit 621 := opposite (k := 620) ((keep (discard t468 empty)) (c17537 sol))
  have t623 : ¬ BitRup.Lit (mask ids).testBit 623 := opposite (k := 622) ((keep (discard t468 empty)) (c17538 sol))
  have t645 : ¬ BitRup.Lit (mask ids).testBit 645 := opposite (k := 644) ((keep (discard t468 empty)) (c17539 sol))
  have t647 : ¬ BitRup.Lit (mask ids).testBit 647 := opposite (k := 646) ((keep (discard t468 empty)) (c17540 sol))
  have t707 : ¬ BitRup.Lit (mask ids).testBit 707 := opposite (k := 706) ((keep (discard t468 empty)) (c17544 sol))
  have t713 : ¬ BitRup.Lit (mask ids).testBit 713 := opposite (k := 712) ((keep (discard t468 empty)) (c17547 sol))
  have t715 : ¬ BitRup.Lit (mask ids).testBit 715 := opposite (k := 714) ((keep (discard t468 empty)) (c17548 sol))
  have t517 : ¬ BitRup.Lit (mask ids).testBit 517 := opposite (k := 516) ((keep (discard t468 empty)) (c17706 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t223 : ¬ BitRup.Lit (mask ids).testBit 223 := opposite (k := 222) ((discard t468 (keep empty)) (c17947 sol))
  have t227 : ¬ BitRup.Lit (mask ids).testBit 227 := opposite (k := 226) ((discard t468 (keep empty)) (c18398 sol))
  have t231 : ¬ BitRup.Lit (mask ids).testBit 231 := opposite (k := 230) ((discard t468 (keep empty)) (c18400 sol))
  have t235 : ¬ BitRup.Lit (mask ids).testBit 235 := opposite (k := 234) ((discard t468 (keep empty)) (c18402 sol))
  have t693 : ¬ BitRup.Lit (mask ids).testBit 693 := opposite (k := 692) ((keep (discard t542 (discard t468 (discard t707 empty)))) (c51534 sol))
  have t221 : ¬ BitRup.Lit (mask ids).testBit 221 := opposite (k := 220) ((discard t468 (keep empty)) (c101370 sol))
  have t249 : ¬ BitRup.Lit (mask ids).testBit 249 := opposite (k := 248) ((discard t468 (keep empty)) (c101371 sol))
  have t257 : ¬ BitRup.Lit (mask ids).testBit 257 := opposite (k := 256) ((discard t468 (keep empty)) (c101372 sol))
  have t525 : ¬ BitRup.Lit (mask ids).testBit 525 := opposite (k := 524) ((discard t468 (keep empty)) (c101373 sol))
  have t527 : ¬ BitRup.Lit (mask ids).testBit 527 := opposite (k := 526) ((discard t468 (keep empty)) (c101374 sol))
  have t523 : ¬ BitRup.Lit (mask ids).testBit 523 := opposite (k := 522) ((discard t542 (keep empty)) (c4848 sol))
  have t518 : ¬ BitRup.Lit (mask ids).testBit 518 := opposite (k := 519) ((discard t517 (keep (discard t521 (discard t523 (discard t525 (discard t527 empty)))))) (c14 sol))
  have t225 : ¬ BitRup.Lit (mask ids).testBit 225 := opposite (k := 224) ((discard t468 (keep (discard t693 empty))) (c18397 sol))
  have t709 : ¬ BitRup.Lit (mask ids).testBit 709 := opposite (k := 708) ((keep (discard t468 (discard t249 empty))) (c17545 sol))
  have t711 : ¬ BitRup.Lit (mask ids).testBit 711 := opposite (k := 710) ((keep (discard t468 (discard t257 empty))) (c17546 sol))
  have t675 : ¬ BitRup.Lit (mask ids).testBit 675 := opposite (k := 674) ((keep (discard t542 (discard t518 (discard t468 empty)))) (c51526 sol))
  have t672 : ¬ BitRup.Lit (mask ids).testBit 672 := opposite (k := 673) ((discard t73 (discard t75 (discard t129 (discard t131 (discard t301 (discard t303 (discard t349 (discard t351 (discard t393 (discard t395 (discard t433 (discard t435 (discard t489 (discard t491 (discard t581 (discard t583 (discard t621 (discard t623 (discard t645 (discard t647 (keep (discard t675 (discard t689 (discard t691 (discard t705 (discard t707 (discard t709 (discard t711 (discard t713 (discard t715 empty)))))))))))))))))))))))))))))) (c26 sol))
  have t229 : ¬ BitRup.Lit (mask ids).testBit 229 := opposite (k := 228) ((discard t672 (keep (discard t487 empty))) (c12356 sol))
  have t244 : ¬ BitRup.Lit (mask ids).testBit 244 := opposite (k := 245) ((discard t672 (discard t468 (keep empty))) (c17541 sol))
  have t232 : ¬ BitRup.Lit (mask ids).testBit 232 := opposite (k := 233) ((discard t149 (discard t151 (discard t181 (discard t183 (discard t209 (discard t211 (discard t213 (discard t215 (discard t217 (discard t219 (discard t221 (discard t223 (discard t225 (discard t227 (discard t229 (discard t231 (keep (discard t235 empty)))))))))))))))))) (c5 sol))
  exact (discard t542 (discard t518 (discard t244 (discard t232 (discard t527 empty))))) (c54651 sol)

private theorem c101377 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,668] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t668 : ¬ BitRup.Lit (mask ids).testBit 668 := fun h => no ⟨668, by decide, h⟩
  have t220 : ¬ BitRup.Lit (mask ids).testBit 220 := opposite (k := 221) ((discard t668 (discard t468 (keep empty))) (c17133 sol))
  exact (discard t468 (discard t220 empty)) (c101370 sol)

private theorem c101378 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,670] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t670 : ¬ BitRup.Lit (mask ids).testBit 670 := fun h => no ⟨670, by decide, h⟩
  have t213 : ¬ BitRup.Lit (mask ids).testBit 213 := opposite (k := 212) ((keep empty) (c101260 sol))
  have t237 : ¬ BitRup.Lit (mask ids).testBit 237 := opposite (k := 236) ((keep empty) (c101261 sol))
  have t471 : ¬ BitRup.Lit (mask ids).testBit 471 := opposite (k := 470) ((keep (discard t468 empty)) (c4223 sol))
  have t489 : ¬ BitRup.Lit (mask ids).testBit 489 := opposite (k := 488) ((keep (discard t468 empty)) (c4502 sol))
  have t155 : ¬ BitRup.Lit (mask ids).testBit 155 := opposite (k := 154) ((discard t468 (keep empty)) (c10853 sol))
  have t153 : ¬ BitRup.Lit (mask ids).testBit 153 := opposite (k := 152) ((discard t468 (keep empty)) (c11138 sol))
  have t187 : ¬ BitRup.Lit (mask ids).testBit 187 := opposite (k := 186) ((discard t468 (keep empty)) (c11430 sol))
  have t185 : ¬ BitRup.Lit (mask ids).testBit 185 := opposite (k := 184) ((discard t468 (keep empty)) (c11686 sol))
  have t215 : ¬ BitRup.Lit (mask ids).testBit 215 := opposite (k := 214) ((discard t468 (keep empty)) (c11964 sol))
  have t239 : ¬ BitRup.Lit (mask ids).testBit 239 := opposite (k := 238) ((discard t468 (keep empty)) (c12465 sol))
  have t243 : ¬ BitRup.Lit (mask ids).testBit 243 := opposite (k := 242) ((discard t468 (keep empty)) (c16621 sol))
  have t241 : ¬ BitRup.Lit (mask ids).testBit 241 := opposite (k := 240) ((discard t468 (keep empty)) (c16777 sol))
  have t247 : ¬ BitRup.Lit (mask ids).testBit 247 := opposite (k := 246) ((discard t468 (keep empty)) (c17966 sol))
  have t251 : ¬ BitRup.Lit (mask ids).testBit 251 := opposite (k := 250) ((discard t468 (keep empty)) (c18687 sol))
  have t255 : ¬ BitRup.Lit (mask ids).testBit 255 := opposite (k := 254) ((discard t468 (keep empty)) (c18689 sol))
  have t259 : ¬ BitRup.Lit (mask ids).testBit 259 := opposite (k := 258) ((discard t468 (keep empty)) (c18691 sol))
  have t249 : ¬ BitRup.Lit (mask ids).testBit 249 := opposite (k := 248) ((discard t468 (keep empty)) (c101371 sol))
  have t257 : ¬ BitRup.Lit (mask ids).testBit 257 := opposite (k := 256) ((discard t468 (keep empty)) (c101372 sol))
  have t245 : ¬ BitRup.Lit (mask ids).testBit 245 := opposite (k := 244) ((discard t670 (keep (discard t489 empty))) (c12741 sol))
  have t253 : ¬ BitRup.Lit (mask ids).testBit 253 := opposite (k := 252) ((discard t670 (keep (discard t471 empty))) (c12809 sol))
  exact (discard t153 (discard t155 (discard t185 (discard t187 (discard t213 (discard t215 (discard t237 (discard t239 (discard t241 (discard t243 (discard t245 (discard t247 (discard t249 (discard t251 (discard t253 (discard t255 (discard t257 (discard t259 empty)))))))))))))))))) (c6 sol)

private theorem c101379 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,692] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t692 : ¬ BitRup.Lit (mask ids).testBit 692 := fun h => no ⟨692, by decide, h⟩
  have t583 : ¬ BitRup.Lit (mask ids).testBit 583 := opposite (k := 582) ((keep empty) (c101274 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t705 : ¬ BitRup.Lit (mask ids).testBit 705 := opposite (k := 704) ((keep empty) (c101287 sol))
  have t489 : ¬ BitRup.Lit (mask ids).testBit 489 := opposite (k := 488) ((keep (discard t468 empty)) (c4502 sol))
  have t491 : ¬ BitRup.Lit (mask ids).testBit 491 := opposite (k := 490) ((keep (discard t468 empty)) (c4538 sol))
  have t581 : ¬ BitRup.Lit (mask ids).testBit 581 := opposite (k := 580) ((keep (discard t468 empty)) (c5343 sol))
  have t73 : ¬ BitRup.Lit (mask ids).testBit 73 := opposite (k := 72) ((discard t468 (keep empty)) (c8717 sol))
  have t75 : ¬ BitRup.Lit (mask ids).testBit 75 := opposite (k := 74) ((discard t468 (keep empty)) (c9385 sol))
  have t129 : ¬ BitRup.Lit (mask ids).testBit 129 := opposite (k := 128) ((discard t468 (keep empty)) (c10037 sol))
  have t131 : ¬ BitRup.Lit (mask ids).testBit 131 := opposite (k := 130) ((discard t468 (keep empty)) (c10655 sol))
  have t301 : ¬ BitRup.Lit (mask ids).testBit 301 := opposite (k := 300) ((discard t468 (keep empty)) (c13278 sol))
  have t303 : ¬ BitRup.Lit (mask ids).testBit 303 := opposite (k := 302) ((discard t468 (keep empty)) (c13790 sol))
  have t349 : ¬ BitRup.Lit (mask ids).testBit 349 := opposite (k := 348) ((discard t468 (keep empty)) (c14281 sol))
  have t351 : ¬ BitRup.Lit (mask ids).testBit 351 := opposite (k := 350) ((discard t468 (keep empty)) (c14739 sol))
  have t393 : ¬ BitRup.Lit (mask ids).testBit 393 := opposite (k := 392) ((discard t468 (keep empty)) (c15218 sol))
  have t395 : ¬ BitRup.Lit (mask ids).testBit 395 := opposite (k := 394) ((discard t468 (keep empty)) (c15654 sol))
  have t433 : ¬ BitRup.Lit (mask ids).testBit 433 := opposite (k := 432) ((discard t468 (keep empty)) (c16081 sol))
  have t435 : ¬ BitRup.Lit (mask ids).testBit 435 := opposite (k := 434) ((discard t468 (keep empty)) (c16471 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t621 : ¬ BitRup.Lit (mask ids).testBit 621 := opposite (k := 620) ((keep (discard t468 empty)) (c17537 sol))
  have t623 : ¬ BitRup.Lit (mask ids).testBit 623 := opposite (k := 622) ((keep (discard t468 empty)) (c17538 sol))
  have t645 : ¬ BitRup.Lit (mask ids).testBit 645 := opposite (k := 644) ((keep (discard t468 empty)) (c17539 sol))
  have t647 : ¬ BitRup.Lit (mask ids).testBit 647 := opposite (k := 646) ((keep (discard t468 empty)) (c17540 sol))
  have t707 : ¬ BitRup.Lit (mask ids).testBit 707 := opposite (k := 706) ((keep (discard t468 empty)) (c17544 sol))
  have t713 : ¬ BitRup.Lit (mask ids).testBit 713 := opposite (k := 712) ((keep (discard t468 empty)) (c17547 sol))
  have t715 : ¬ BitRup.Lit (mask ids).testBit 715 := opposite (k := 714) ((keep (discard t468 empty)) (c17548 sol))
  have t543 : ¬ BitRup.Lit (mask ids).testBit 543 := opposite (k := 542) ((discard t692 (keep (discard t468 (discard t707 empty)))) (c51534 sol))
  have t541 : ¬ BitRup.Lit (mask ids).testBit 541 := opposite (k := 540) ((discard t692 (keep (discard t468 empty))) (c85471 sol))
  have t525 : ¬ BitRup.Lit (mask ids).testBit 525 := opposite (k := 524) ((discard t468 (keep empty)) (c101373 sol))
  have t527 : ¬ BitRup.Lit (mask ids).testBit 527 := opposite (k := 526) ((discard t468 (keep empty)) (c101374 sol))
  have t677 : ¬ BitRup.Lit (mask ids).testBit 677 := opposite (k := 676) ((discard t692 (keep empty)) (c7341 sol))
  have t709 : ¬ BitRup.Lit (mask ids).testBit 709 := opposite (k := 708) ((keep (discard t692 empty)) (c7625 sol))
  have t711 : ¬ BitRup.Lit (mask ids).testBit 711 := opposite (k := 710) ((keep (discard t692 empty)) (c7675 sol))
  have t729 : ¬ BitRup.Lit (mask ids).testBit 729 := opposite (k := 728) ((keep (discard t692 empty)) (c20747 sol))
  have t730 : ¬ BitRup.Lit (mask ids).testBit 730 := opposite (k := 731) ((discard t525 (discard t527 (discard t541 (discard t543 (discard t729 (keep empty)))))) (c29 sol))
  have t673 : ¬ BitRup.Lit (mask ids).testBit 673 := opposite (k := 672) ((discard t730 (discard t692 (keep (discard t677 empty)))) (c97736 sol))
  have t674 : ¬ BitRup.Lit (mask ids).testBit 674 := opposite (k := 675) ((discard t73 (discard t75 (discard t129 (discard t131 (discard t301 (discard t303 (discard t349 (discard t351 (discard t393 (discard t395 (discard t433 (discard t435 (discard t489 (discard t491 (discard t581 (discard t583 (discard t621 (discard t623 (discard t645 (discard t647 (discard t673 (keep (discard t689 (discard t691 (discard t705 (discard t707 (discard t709 (discard t711 (discard t713 (discard t715 empty)))))))))))))))))))))))))))))) (c26 sol))
  exact (discard t730 (discard t692 (discard t674 empty))) (c91012 sol)

private theorem c101380 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,672] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t672 : ¬ BitRup.Lit (mask ids).testBit 672 := fun h => no ⟨672, by decide, h⟩
  have t209 : ¬ BitRup.Lit (mask ids).testBit 209 := opposite (k := 208) ((keep empty) (c101259 sol))
  have t213 : ¬ BitRup.Lit (mask ids).testBit 213 := opposite (k := 212) ((keep empty) (c101260 sol))
  have t553 : ¬ BitRup.Lit (mask ids).testBit 553 := opposite (k := 552) ((keep empty) (c101271 sol))
  have t577 : ¬ BitRup.Lit (mask ids).testBit 577 := opposite (k := 576) ((keep empty) (c101273 sol))
  have t657 : ¬ BitRup.Lit (mask ids).testBit 657 := opposite (k := 656) ((keep empty) (c101282 sol))
  have t685 : ¬ BitRup.Lit (mask ids).testBit 685 := opposite (k := 684) ((keep empty) (c101284 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t485 : ¬ BitRup.Lit (mask ids).testBit 485 := opposite (k := 484) ((keep (discard t468 empty)) (c4433 sol))
  have t487 : ¬ BitRup.Lit (mask ids).testBit 487 := opposite (k := 486) ((keep (discard t468 empty)) (c4467 sol))
  have t491 : ¬ BitRup.Lit (mask ids).testBit 491 := opposite (k := 490) ((keep (discard t468 empty)) (c4538 sol))
  have t579 : ¬ BitRup.Lit (mask ids).testBit 579 := opposite (k := 578) ((keep (discard t468 empty)) (c5306 sol))
  have t69 : ¬ BitRup.Lit (mask ids).testBit 69 := opposite (k := 68) ((discard t468 (keep empty)) (c8665 sol))
  have t71 : ¬ BitRup.Lit (mask ids).testBit 71 := opposite (k := 70) ((discard t468 (keep empty)) (c9337 sol))
  have t125 : ¬ BitRup.Lit (mask ids).testBit 125 := opposite (k := 124) ((discard t468 (keep empty)) (c9989 sol))
  have t127 : ¬ BitRup.Lit (mask ids).testBit 127 := opposite (k := 126) ((discard t468 (keep empty)) (c10611 sol))
  have t151 : ¬ BitRup.Lit (mask ids).testBit 151 := opposite (k := 150) ((discard t468 (keep empty)) (c10813 sol))
  have t149 : ¬ BitRup.Lit (mask ids).testBit 149 := opposite (k := 148) ((discard t468 (keep empty)) (c11098 sol))
  have t183 : ¬ BitRup.Lit (mask ids).testBit 183 := opposite (k := 182) ((discard t468 (keep empty)) (c11392 sol))
  have t181 : ¬ BitRup.Lit (mask ids).testBit 181 := opposite (k := 180) ((discard t468 (keep empty)) (c11648 sol))
  have t211 : ¬ BitRup.Lit (mask ids).testBit 211 := opposite (k := 210) ((discard t468 (keep empty)) (c11939 sol))
  have t215 : ¬ BitRup.Lit (mask ids).testBit 215 := opposite (k := 214) ((discard t468 (keep empty)) (c11964 sol))
  have t297 : ¬ BitRup.Lit (mask ids).testBit 297 := opposite (k := 296) ((discard t468 (keep empty)) (c13234 sol))
  have t299 : ¬ BitRup.Lit (mask ids).testBit 299 := opposite (k := 298) ((discard t468 (keep empty)) (c13750 sol))
  have t345 : ¬ BitRup.Lit (mask ids).testBit 345 := opposite (k := 344) ((discard t468 (keep empty)) (c14241 sol))
  have t347 : ¬ BitRup.Lit (mask ids).testBit 347 := opposite (k := 346) ((discard t468 (keep empty)) (c14703 sol))
  have t389 : ¬ BitRup.Lit (mask ids).testBit 389 := opposite (k := 388) ((discard t468 (keep empty)) (c15182 sol))
  have t391 : ¬ BitRup.Lit (mask ids).testBit 391 := opposite (k := 390) ((discard t468 (keep empty)) (c15622 sol))
  have t429 : ¬ BitRup.Lit (mask ids).testBit 429 := opposite (k := 428) ((discard t468 (keep empty)) (c16049 sol))
  have t431 : ¬ BitRup.Lit (mask ids).testBit 431 := opposite (k := 430) ((discard t468 (keep empty)) (c16443 sol))
  have t219 : ¬ BitRup.Lit (mask ids).testBit 219 := opposite (k := 218) ((discard t468 (keep empty)) (c16595 sol))
  have t217 : ¬ BitRup.Lit (mask ids).testBit 217 := opposite (k := 216) ((discard t468 (keep empty)) (c16751 sol))
  have t617 : ¬ BitRup.Lit (mask ids).testBit 617 := opposite (k := 616) ((keep (discard t468 empty)) (c17129 sol))
  have t619 : ¬ BitRup.Lit (mask ids).testBit 619 := opposite (k := 618) ((keep (discard t468 empty)) (c17130 sol))
  have t641 : ¬ BitRup.Lit (mask ids).testBit 641 := opposite (k := 640) ((keep (discard t468 empty)) (c17131 sol))
  have t643 : ¬ BitRup.Lit (mask ids).testBit 643 := opposite (k := 642) ((keep (discard t468 empty)) (c17132 sol))
  have t687 : ¬ BitRup.Lit (mask ids).testBit 687 := opposite (k := 686) ((keep (discard t468 empty)) (c17136 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t468 empty)) (c17141 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t468 empty)) (c17142 sol))
  have t244 : ¬ BitRup.Lit (mask ids).testBit 244 := opposite (k := 245) ((discard t672 (discard t468 (keep empty))) (c17541 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t537 : ¬ BitRup.Lit (mask ids).testBit 537 := opposite (k := 536) ((keep (discard t468 empty)) (c17711 sol))
  have t223 : ¬ BitRup.Lit (mask ids).testBit 223 := opposite (k := 222) ((discard t468 (keep empty)) (c17947 sol))
  have t227 : ¬ BitRup.Lit (mask ids).testBit 227 := opposite (k := 226) ((discard t468 (keep empty)) (c18398 sol))
  have t231 : ¬ BitRup.Lit (mask ids).testBit 231 := opposite (k := 230) ((discard t468 (keep empty)) (c18400 sol))
  have t235 : ¬ BitRup.Lit (mask ids).testBit 235 := opposite (k := 234) ((discard t468 (keep empty)) (c18402 sol))
  have t255 : ¬ BitRup.Lit (mask ids).testBit 255 := opposite (k := 254) ((discard t468 (keep empty)) (c18689 sol))
  have t525 : ¬ BitRup.Lit (mask ids).testBit 525 := opposite (k := 524) ((discard t672 (keep (discard t468 (discard t687 empty)))) (c67867 sol))
  have t541 : ¬ BitRup.Lit (mask ids).testBit 541 := opposite (k := 540) ((discard t672 (keep (discard t468 (discard t691 empty)))) (c85477 sol))
  have t221 : ¬ BitRup.Lit (mask ids).testBit 221 := opposite (k := 220) ((discard t468 (keep empty)) (c101370 sol))
  have t527 : ¬ BitRup.Lit (mask ids).testBit 527 := opposite (k := 526) ((discard t468 (keep empty)) (c101374 sol))
  have t543 : ¬ BitRup.Lit (mask ids).testBit 543 := opposite (k := 542) ((discard t468 (keep empty)) (c101376 sol))
  have t669 : ¬ BitRup.Lit (mask ids).testBit 669 := opposite (k := 668) ((discard t468 (keep empty)) (c101377 sol))
  have t671 : ¬ BitRup.Lit (mask ids).testBit 671 := opposite (k := 670) ((discard t468 (keep empty)) (c101378 sol))
  have t693 : ¬ BitRup.Lit (mask ids).testBit 693 := opposite (k := 692) ((discard t468 (keep empty)) (c101379 sol))
  have t667 : ¬ BitRup.Lit (mask ids).testBit 667 := opposite (k := 666) ((discard t672 (keep empty)) (c6923 sol))
  have t171 : ¬ BitRup.Lit (mask ids).testBit 171 := opposite (k := 170) ((discard t672 (keep empty)) (c10998 sol))
  have t169 : ¬ BitRup.Lit (mask ids).testBit 169 := opposite (k := 168) ((discard t672 (keep empty)) (c11281 sol))
  have t203 : ¬ BitRup.Lit (mask ids).testBit 203 := opposite (k := 202) ((discard t672 (keep empty)) (c11567 sol))
  have t201 : ¬ BitRup.Lit (mask ids).testBit 201 := opposite (k := 200) ((discard t672 (keep empty)) (c11822 sol))
  have t229 : ¬ BitRup.Lit (mask ids).testBit 229 := opposite (k := 228) ((discard t672 (keep (discard t487 empty))) (c12356 sol))
  have t253 : ¬ BitRup.Lit (mask ids).testBit 253 := opposite (k := 252) ((discard t672 (keep (discard t485 empty))) (c12810 sol))
  have t459 : ¬ BitRup.Lit (mask ids).testBit 459 := opposite (k := 458) ((discard t672 (keep empty)) (c16719 sol))
  have t457 : ¬ BitRup.Lit (mask ids).testBit 457 := opposite (k := 456) ((discard t672 (keep empty)) (c16877 sol))
  have t555 : ¬ BitRup.Lit (mask ids).testBit 555 := opposite (k := 554) ((discard t672 (keep empty)) (c18040 sol))
  have t599 : ¬ BitRup.Lit (mask ids).testBit 599 := opposite (k := 598) ((discard t672 (keep empty)) (c18907 sol))
  have t659 : ¬ BitRup.Lit (mask ids).testBit 659 := opposite (k := 658) ((discard t672 (keep empty)) (c20002 sol))
  have t729 : ¬ BitRup.Lit (mask ids).testBit 729 := opposite (k := 728) ((keep (discard t672 empty)) (c20497 sol))
  have t663 : ¬ BitRup.Lit (mask ids).testBit 663 := opposite (k := 662) ((discard t672 (keep empty)) (c20763 sol))
  have t661 : ¬ BitRup.Lit (mask ids).testBit 661 := opposite (k := 660) ((discard t672 (keep (discard t693 empty))) (c20786 sol))
  have t596 : ¬ BitRup.Lit (mask ids).testBit 596 := opposite (k := 597) ((discard t169 (discard t171 (discard t201 (discard t203 (discard t229 (discard t231 (discard t253 (discard t255 (discard t457 (discard t459 (discard t553 (discard t555 (keep (discard t599 (discard t657 (discard t659 (discard t661 (discard t663 empty)))))))))))))))))) (c22 sol))
  have t694 : ¬ BitRup.Lit (mask ids).testBit 694 := opposite (k := 695) ((discard t69 (discard t71 (discard t125 (discard t127 (discard t297 (discard t299 (discard t345 (discard t347 (discard t389 (discard t391 (discard t429 (discard t431 (discard t485 (discard t487 (discard t577 (discard t579 (discard t617 (discard t619 (discard t641 (discard t643 (discard t669 (discard t671 (discard t685 (discard t687 (discard t689 (discard t691 (discard t693 (keep (discard t697 (discard t699 empty)))))))))))))))))))))))))))))) (c24 sol))
  have t225 : ¬ BitRup.Lit (mask ids).testBit 225 := opposite (k := 224) ((discard t694 (keep (discard t491 empty))) (c12319 sol))
  have t232 : ¬ BitRup.Lit (mask ids).testBit 232 := opposite (k := 233) ((discard t149 (discard t151 (discard t181 (discard t183 (discard t209 (discard t211 (discard t213 (discard t215 (discard t217 (discard t219 (discard t221 (discard t223 (discard t225 (discard t227 (discard t229 (discard t231 (keep (discard t235 empty)))))))))))))))))) (c5 sol))
  have t730 : ¬ BitRup.Lit (mask ids).testBit 730 := opposite (k := 731) ((discard t525 (discard t527 (discard t541 (discard t543 (discard t729 (keep empty)))))) (c29 sol))
  have t523 : ¬ BitRup.Lit (mask ids).testBit 523 := opposite (k := 522) ((discard t730 (discard t596 (keep (discard t232 (discard t527 empty))))) (c32855 sol))
  have t538 : ¬ BitRup.Lit (mask ids).testBit 538 := opposite (k := 539) ((discard t521 (discard t523 (discard t537 (keep (discard t541 (discard t543 empty)))))) (c16 sol))
  have t519 : ¬ BitRup.Lit (mask ids).testBit 519 := opposite (k := 518) ((discard t730 (discard t694 (keep (discard t468 (discard t667 empty))))) (c88046 sol))
  exact (discard t730 (discard t596 (discard t538 (discard t244 (discard t232 (discard t519 empty)))))) (c35323 sol)

private theorem c101381 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,674] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t674 : ¬ BitRup.Lit (mask ids).testBit 674 := fun h => no ⟨674, by decide, h⟩
  have t577 : ¬ BitRup.Lit (mask ids).testBit 577 := opposite (k := 576) ((keep empty) (c101273 sol))
  have t685 : ¬ BitRup.Lit (mask ids).testBit 685 := opposite (k := 684) ((keep empty) (c101284 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t485 : ¬ BitRup.Lit (mask ids).testBit 485 := opposite (k := 484) ((keep (discard t468 empty)) (c4433 sol))
  have t487 : ¬ BitRup.Lit (mask ids).testBit 487 := opposite (k := 486) ((keep (discard t468 empty)) (c4467 sol))
  have t579 : ¬ BitRup.Lit (mask ids).testBit 579 := opposite (k := 578) ((keep (discard t468 empty)) (c5306 sol))
  have t69 : ¬ BitRup.Lit (mask ids).testBit 69 := opposite (k := 68) ((discard t468 (keep empty)) (c8665 sol))
  have t71 : ¬ BitRup.Lit (mask ids).testBit 71 := opposite (k := 70) ((discard t468 (keep empty)) (c9337 sol))
  have t125 : ¬ BitRup.Lit (mask ids).testBit 125 := opposite (k := 124) ((discard t468 (keep empty)) (c9989 sol))
  have t127 : ¬ BitRup.Lit (mask ids).testBit 127 := opposite (k := 126) ((discard t468 (keep empty)) (c10611 sol))
  have t297 : ¬ BitRup.Lit (mask ids).testBit 297 := opposite (k := 296) ((discard t468 (keep empty)) (c13234 sol))
  have t299 : ¬ BitRup.Lit (mask ids).testBit 299 := opposite (k := 298) ((discard t468 (keep empty)) (c13750 sol))
  have t345 : ¬ BitRup.Lit (mask ids).testBit 345 := opposite (k := 344) ((discard t468 (keep empty)) (c14241 sol))
  have t347 : ¬ BitRup.Lit (mask ids).testBit 347 := opposite (k := 346) ((discard t468 (keep empty)) (c14703 sol))
  have t389 : ¬ BitRup.Lit (mask ids).testBit 389 := opposite (k := 388) ((discard t468 (keep empty)) (c15182 sol))
  have t391 : ¬ BitRup.Lit (mask ids).testBit 391 := opposite (k := 390) ((discard t468 (keep empty)) (c15622 sol))
  have t429 : ¬ BitRup.Lit (mask ids).testBit 429 := opposite (k := 428) ((discard t468 (keep empty)) (c16049 sol))
  have t431 : ¬ BitRup.Lit (mask ids).testBit 431 := opposite (k := 430) ((discard t468 (keep empty)) (c16443 sol))
  have t617 : ¬ BitRup.Lit (mask ids).testBit 617 := opposite (k := 616) ((keep (discard t468 empty)) (c17129 sol))
  have t619 : ¬ BitRup.Lit (mask ids).testBit 619 := opposite (k := 618) ((keep (discard t468 empty)) (c17130 sol))
  have t641 : ¬ BitRup.Lit (mask ids).testBit 641 := opposite (k := 640) ((keep (discard t468 empty)) (c17131 sol))
  have t643 : ¬ BitRup.Lit (mask ids).testBit 643 := opposite (k := 642) ((keep (discard t468 empty)) (c17132 sol))
  have t687 : ¬ BitRup.Lit (mask ids).testBit 687 := opposite (k := 686) ((keep (discard t468 empty)) (c17136 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t468 empty)) (c17141 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t468 empty)) (c17142 sol))
  have t521 : ¬ BitRup.Lit (mask ids).testBit 521 := opposite (k := 520) ((keep (discard t468 empty)) (c17707 sol))
  have t537 : ¬ BitRup.Lit (mask ids).testBit 537 := opposite (k := 536) ((keep (discard t468 empty)) (c17711 sol))
  have t541 : ¬ BitRup.Lit (mask ids).testBit 541 := opposite (k := 540) ((discard t468 (keep empty)) (c101375 sol))
  have t543 : ¬ BitRup.Lit (mask ids).testBit 543 := opposite (k := 542) ((discard t468 (keep empty)) (c101376 sol))
  have t669 : ¬ BitRup.Lit (mask ids).testBit 669 := opposite (k := 668) ((discard t468 (keep empty)) (c101377 sol))
  have t671 : ¬ BitRup.Lit (mask ids).testBit 671 := opposite (k := 670) ((discard t468 (keep empty)) (c101378 sol))
  have t693 : ¬ BitRup.Lit (mask ids).testBit 693 := opposite (k := 692) ((discard t468 (keep empty)) (c101379 sol))
  have t694 : ¬ BitRup.Lit (mask ids).testBit 694 := opposite (k := 695) ((discard t69 (discard t71 (discard t125 (discard t127 (discard t297 (discard t299 (discard t345 (discard t347 (discard t389 (discard t391 (discard t429 (discard t431 (discard t485 (discard t487 (discard t577 (discard t579 (discard t617 (discard t619 (discard t641 (discard t643 (discard t669 (discard t671 (discard t685 (discard t687 (discard t689 (discard t691 (discard t693 (keep (discard t697 (discard t699 empty)))))))))))))))))))))))))))))) (c24 sol))
  have t539 : ¬ BitRup.Lit (mask ids).testBit 539 := opposite (k := 538) ((discard t694 (discard t674 (keep (discard t468 empty)))) (c88052 sol))
  have t523 : ¬ BitRup.Lit (mask ids).testBit 523 := opposite (k := 522) ((discard t694 (discard t674 (keep (discard t468 empty)))) (c88478 sol))
  exact (discard t521 (discard t523 (discard t537 (discard t539 (discard t541 (discard t543 empty)))))) (c16 sol)

private theorem c101382 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,708] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t708 : ¬ BitRup.Lit (mask ids).testBit 708 := fun h => no ⟨708, by decide, h⟩
  have t248 : ¬ BitRup.Lit (mask ids).testBit 248 := opposite (k := 249) ((discard t708 (discard t468 (keep empty))) (c17545 sol))
  exact (discard t468 (discard t248 empty)) (c101371 sol)

private theorem c101383 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468,710] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t710 : ¬ BitRup.Lit (mask ids).testBit 710 := fun h => no ⟨710, by decide, h⟩
  have t256 : ¬ BitRup.Lit (mask ids).testBit 256 := opposite (k := 257) ((discard t710 (discard t468 (keep empty))) (c17546 sol))
  exact (discard t468 (discard t256 empty)) (c101372 sol)

private theorem c101384 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [468] :=
by
  apply Classical.byContradiction
  intro no
  have t468 : ¬ BitRup.Lit (mask ids).testBit 468 := fun h => no ⟨468, by decide, h⟩
  have t583 : ¬ BitRup.Lit (mask ids).testBit 583 := opposite (k := 582) ((keep empty) (c101274 sol))
  have t689 : ¬ BitRup.Lit (mask ids).testBit 689 := opposite (k := 688) ((keep empty) (c101285 sol))
  have t705 : ¬ BitRup.Lit (mask ids).testBit 705 := opposite (k := 704) ((keep empty) (c101287 sol))
  have t489 : ¬ BitRup.Lit (mask ids).testBit 489 := opposite (k := 488) ((keep (discard t468 empty)) (c4502 sol))
  have t491 : ¬ BitRup.Lit (mask ids).testBit 491 := opposite (k := 490) ((keep (discard t468 empty)) (c4538 sol))
  have t581 : ¬ BitRup.Lit (mask ids).testBit 581 := opposite (k := 580) ((keep (discard t468 empty)) (c5343 sol))
  have t73 : ¬ BitRup.Lit (mask ids).testBit 73 := opposite (k := 72) ((discard t468 (keep empty)) (c8717 sol))
  have t75 : ¬ BitRup.Lit (mask ids).testBit 75 := opposite (k := 74) ((discard t468 (keep empty)) (c9385 sol))
  have t129 : ¬ BitRup.Lit (mask ids).testBit 129 := opposite (k := 128) ((discard t468 (keep empty)) (c10037 sol))
  have t131 : ¬ BitRup.Lit (mask ids).testBit 131 := opposite (k := 130) ((discard t468 (keep empty)) (c10655 sol))
  have t301 : ¬ BitRup.Lit (mask ids).testBit 301 := opposite (k := 300) ((discard t468 (keep empty)) (c13278 sol))
  have t303 : ¬ BitRup.Lit (mask ids).testBit 303 := opposite (k := 302) ((discard t468 (keep empty)) (c13790 sol))
  have t349 : ¬ BitRup.Lit (mask ids).testBit 349 := opposite (k := 348) ((discard t468 (keep empty)) (c14281 sol))
  have t351 : ¬ BitRup.Lit (mask ids).testBit 351 := opposite (k := 350) ((discard t468 (keep empty)) (c14739 sol))
  have t393 : ¬ BitRup.Lit (mask ids).testBit 393 := opposite (k := 392) ((discard t468 (keep empty)) (c15218 sol))
  have t395 : ¬ BitRup.Lit (mask ids).testBit 395 := opposite (k := 394) ((discard t468 (keep empty)) (c15654 sol))
  have t433 : ¬ BitRup.Lit (mask ids).testBit 433 := opposite (k := 432) ((discard t468 (keep empty)) (c16081 sol))
  have t435 : ¬ BitRup.Lit (mask ids).testBit 435 := opposite (k := 434) ((discard t468 (keep empty)) (c16471 sol))
  have t691 : ¬ BitRup.Lit (mask ids).testBit 691 := opposite (k := 690) ((keep (discard t468 empty)) (c17138 sol))
  have t621 : ¬ BitRup.Lit (mask ids).testBit 621 := opposite (k := 620) ((keep (discard t468 empty)) (c17537 sol))
  have t623 : ¬ BitRup.Lit (mask ids).testBit 623 := opposite (k := 622) ((keep (discard t468 empty)) (c17538 sol))
  have t645 : ¬ BitRup.Lit (mask ids).testBit 645 := opposite (k := 644) ((keep (discard t468 empty)) (c17539 sol))
  have t647 : ¬ BitRup.Lit (mask ids).testBit 647 := opposite (k := 646) ((keep (discard t468 empty)) (c17540 sol))
  have t707 : ¬ BitRup.Lit (mask ids).testBit 707 := opposite (k := 706) ((keep (discard t468 empty)) (c17544 sol))
  have t713 : ¬ BitRup.Lit (mask ids).testBit 713 := opposite (k := 712) ((keep (discard t468 empty)) (c17547 sol))
  have t715 : ¬ BitRup.Lit (mask ids).testBit 715 := opposite (k := 714) ((keep (discard t468 empty)) (c17548 sol))
  have t673 : ¬ BitRup.Lit (mask ids).testBit 673 := opposite (k := 672) ((discard t468 (keep empty)) (c101380 sol))
  have t675 : ¬ BitRup.Lit (mask ids).testBit 675 := opposite (k := 674) ((discard t468 (keep empty)) (c101381 sol))
  have t709 : ¬ BitRup.Lit (mask ids).testBit 709 := opposite (k := 708) ((discard t468 (keep empty)) (c101382 sol))
  have t711 : ¬ BitRup.Lit (mask ids).testBit 711 := opposite (k := 710) ((discard t468 (keep empty)) (c101383 sol))
  exact (discard t73 (discard t75 (discard t129 (discard t131 (discard t301 (discard t303 (discard t349 (discard t351 (discard t393 (discard t395 (discard t433 (discard t435 (discard t489 (discard t491 (discard t581 (discard t583 (discard t621 (discard t623 (discard t645 (discard t647 (discard t673 (discard t675 (discard t689 (discard t691 (discard t705 (discard t707 (discard t709 (discard t711 (discard t713 (discard t715 empty)))))))))))))))))))))))))))))) (c26 sol)

def options : List Nat := [234]
theorem excluded {ids : List Nat} (sol : ids∈fullSolutions problem) :
    ∀ i ∈ options, i ∉ ids := by
  unfold options
  apply excludes_cons (from_clause (i := 234) (c101384 sol))
  simp

#print axioms excluded
end Census.DeadOptions.P25.Split
