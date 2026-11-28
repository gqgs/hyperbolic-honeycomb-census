import DeadOptionsP05
import DeadOptionsRup

namespace Census.DeadOptions.P05.Split
open TrivialMask TrivialChain.p0_5 BitRup.Sparse
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c0 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [1,3,5,7,9,11] :=
  geometric cleanOptions good_p0_5 index indexed [1,3,5,7,9,11] (.row 0) (by decide +kernel) sol

private theorem c2 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [97,99,101,103,105,107] :=
  geometric cleanOptions good_p0_5 index indexed [97,99,101,103,105,107] (.row 2) (by decide +kernel) sol

private theorem c4 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [101,103,189,191,193,195] :=
  geometric cleanOptions good_p0_5 index indexed [101,103,189,191,193,195] (.row 4) (by decide +kernel) sol

private theorem c13 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [5,7,693,695,697,699] :=
  geometric cleanOptions good_p0_5 index indexed [5,7,693,695,697,699] (.row 13) (by decide +kernel) sol

private theorem c14 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [9,11,697,699,701,703] :=
  geometric cleanOptions good_p0_5 index indexed [9,11,697,699,701,703] (.row 14) (by decide +kernel) sol

private theorem c17 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [105,107,193,195,777,779] :=
  geometric cleanOptions good_p0_5 index indexed [105,107,193,195,777,779] (.row 17) (by decide +kernel) sol

private theorem c31 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [4,0] :=
  geometric cleanOptions good_p0_5 index indexed [4,0] .clash (by decide +kernel) sol

private theorem c32 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [4,2] :=
  geometric cleanOptions good_p0_5 index indexed [4,2] .clash (by decide +kernel) sol

private theorem c33 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [6,0] :=
  geometric cleanOptions good_p0_5 index indexed [6,0] .clash (by decide +kernel) sol

private theorem c34 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [6,2] :=
  geometric cleanOptions good_p0_5 index indexed [6,2] .clash (by decide +kernel) sol

private theorem c36 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [8,0] :=
  geometric cleanOptions good_p0_5 index indexed [8,0] .clash (by decide +kernel) sol

private theorem c40 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [10,0] :=
  geometric cleanOptions good_p0_5 index indexed [10,0] .clash (by decide +kernel) sol

private theorem c914 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [104,100] :=
  geometric cleanOptions good_p0_5 index indexed [104,100] .clash (by decide +kernel) sol

private theorem c915 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [104,102] :=
  geometric cleanOptions good_p0_5 index indexed [104,102] .clash (by decide +kernel) sol

private theorem c918 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [106,100] :=
  geometric cleanOptions good_p0_5 index indexed [106,100] .clash (by decide +kernel) sol

private theorem c919 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [106,102] :=
  geometric cleanOptions good_p0_5 index indexed [106,102] .clash (by decide +kernel) sol

private theorem c1862 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [192,100] :=
  geometric cleanOptions good_p0_5 index indexed [192,100] .clash (by decide +kernel) sol

private theorem c1863 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [192,102] :=
  geometric cleanOptions good_p0_5 index indexed [192,102] .clash (by decide +kernel) sol

private theorem c1864 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [192,104] :=
  geometric cleanOptions good_p0_5 index indexed [192,104] .clash (by decide +kernel) sol

private theorem c1865 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [192,106] :=
  geometric cleanOptions good_p0_5 index indexed [192,106] .clash (by decide +kernel) sol

private theorem c1868 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [194,100] :=
  geometric cleanOptions good_p0_5 index indexed [194,100] .clash (by decide +kernel) sol

private theorem c1869 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [194,102] :=
  geometric cleanOptions good_p0_5 index indexed [194,102] .clash (by decide +kernel) sol

private theorem c1870 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [194,104] :=
  geometric cleanOptions good_p0_5 index indexed [194,104] .clash (by decide +kernel) sol

private theorem c1871 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [194,106] :=
  geometric cleanOptions good_p0_5 index indexed [194,106] .clash (by decide +kernel) sol

private theorem c10623 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,4] :=
  geometric cleanOptions good_p0_5 index indexed [692,4] .clash (by decide +kernel) sol

private theorem c10624 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,6] :=
  geometric cleanOptions good_p0_5 index indexed [692,6] .clash (by decide +kernel) sol

private theorem c10632 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [696,692] :=
  geometric cleanOptions good_p0_5 index indexed [696,692] .clash (by decide +kernel) sol

private theorem c10638 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [698,692] :=
  geometric cleanOptions good_p0_5 index indexed [698,692] .clash (by decide +kernel) sol

private theorem c10641 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,8] :=
  geometric cleanOptions good_p0_5 index indexed [700,8] .clash (by decide +kernel) sol

private theorem c10642 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,10] :=
  geometric cleanOptions good_p0_5 index indexed [700,10] .clash (by decide +kernel) sol

private theorem c10643 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,696] :=
  geometric cleanOptions good_p0_5 index indexed [700,696] .clash (by decide +kernel) sol

private theorem c10644 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,698] :=
  geometric cleanOptions good_p0_5 index indexed [700,698] .clash (by decide +kernel) sol

private theorem c18602 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [100,0] :=
  geometric cleanOptions good_p0_5 index indexed [100,0] (.polygon 2) (by decide +kernel) sol

private theorem c21773 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,106] :=
  geometric cleanOptions good_p0_5 index indexed [692,106] (.polygon 34) (by decide +kernel) sol

private theorem c24798 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,192] :=
  geometric cleanOptions good_p0_5 index indexed [700,192] (.polygon 56) (by decide +kernel) sol

private theorem c47296 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [778,700,4,189] :=
  geometric cleanOptions good_p0_5 index indexed [778,700,4,189] (.polygon 7) (by decide +kernel) sol

private theorem c47310 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,190,4,777] :=
  geometric cleanOptions good_p0_5 index indexed [700,190,4,777] (.polygon 145) (by decide +kernel) sol

private theorem c47331 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [778,692,10,97] :=
  geometric cleanOptions good_p0_5 index indexed [778,692,10,97] (.polygon 3) (by decide +kernel) sol

private theorem c47348 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,98,10,777] :=
  geometric cleanOptions good_p0_5 index indexed [692,98,10,777] (.polygon 159) (by decide +kernel) sol

private theorem c47385 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [696,190,0,97] :=
  geometric cleanOptions good_p0_5 index indexed [696,190,0,97] (.polygon 139) (by decide +kernel) sol

private theorem c47388 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [696,98,0,189] :=
  geometric cleanOptions good_p0_5 index indexed [696,98,0,189] (.polygon 153) (by decide +kernel) sol

private theorem c47518 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [694,98,0,777] :=
  geometric cleanOptions good_p0_5 index indexed [694,98,0,777] (.polygon 145) (by decide +kernel) sol

private theorem c47519 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [702,190,0,777] :=
  geometric cleanOptions good_p0_5 index indexed [702,190,0,777] (.polygon 159) (by decide +kernel) sol

private theorem c47563 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [694,102,0,777] :=
  geometric cleanOptions good_p0_5 index indexed [694,102,0,777] (.polygon 145) (by decide +kernel) sol

private theorem c47564 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [702,102,0,777] :=
  geometric cleanOptions good_p0_5 index indexed [702,102,0,777] (.polygon 159) (by decide +kernel) sol

private theorem c47734 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [698,190,0,777] :=
  geometric cleanOptions good_p0_5 index indexed [698,190,0,777] (.polygon 145) (by decide +kernel) sol

private theorem c47737 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [698,98,0,777] :=
  geometric cleanOptions good_p0_5 index indexed [698,98,0,777] (.polygon 159) (by decide +kernel) sol

private theorem c47771 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [698,102,0,777] :=
  geometric cleanOptions good_p0_5 index indexed [698,102,0,777] (.polygon 159) (by decide +kernel) sol

private theorem c48038 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,104,8,189] :=
  geometric cleanOptions good_p0_5 index indexed [692,104,8,189] (.polygon 153) (by decide +kernel) sol

private theorem c48147 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,98,2,189] :=
  geometric cleanOptions good_p0_5 index indexed [692,98,2,189] (.polygon 7) (by decide +kernel) sol

private theorem c48171 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [778,702,692,189] :=
  geometric cleanOptions good_p0_5 index indexed [778,702,692,189] (.polygon 153) (by decide +kernel) sol

private theorem c48855 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,98,0,97] :=
  geometric cleanOptions good_p0_5 index indexed [692,98,0,97] (.polygon 139) (by decide +kernel) sol

private theorem c49526 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,190,6,97] :=
  geometric cleanOptions good_p0_5 index indexed [700,190,6,97] (.polygon 139) (by decide +kernel) sol

private theorem c49527 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,106,6,777] :=
  geometric cleanOptions good_p0_5 index indexed [700,106,6,777] (.polygon 145) (by decide +kernel) sol

private theorem c49946 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,102,2,189] :=
  geometric cleanOptions good_p0_5 index indexed [700,102,2,189] (.polygon 7) (by decide +kernel) sol

private theorem c49962 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [778,700,694,97] :=
  geometric cleanOptions good_p0_5 index indexed [778,700,694,97] (.polygon 139) (by decide +kernel) sol

private theorem c49979 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,194,2,97] :=
  geometric cleanOptions good_p0_5 index indexed [700,194,2,97] (.polygon 3) (by decide +kernel) sol

private theorem c50032 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,194,4,189] :=
  geometric cleanOptions good_p0_5 index indexed [700,194,4,189] (.polygon 7) (by decide +kernel) sol

private theorem c50060 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,194,6,97] :=
  geometric cleanOptions good_p0_5 index indexed [700,194,6,97] (.polygon 139) (by decide +kernel) sol

private theorem c51220 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,194,8,97] :=
  geometric cleanOptions good_p0_5 index indexed [692,194,8,97] (.polygon 3) (by decide +kernel) sol

private theorem c51245 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,98,8,189] :=
  geometric cleanOptions good_p0_5 index indexed [692,98,8,189] (.polygon 153) (by decide +kernel) sol

private theorem c52457 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,104,10,97] :=
  geometric cleanOptions good_p0_5 index indexed [692,104,10,97] (.polygon 3) (by decide +kernel) sol

private theorem c52503 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,100,8,97] :=
  geometric cleanOptions good_p0_5 index indexed [692,100,8,97] (.polygon 3) (by decide +kernel) sol

private theorem c52505 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [778,692,8,189] :=
  geometric cleanOptions good_p0_5 index indexed [778,692,8,189] (.polygon 7) (by decide +kernel) sol

private theorem c52553 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,692,100,697] :=
  geometric cleanOptions good_p0_5 index indexed [700,692,100,697] (.polygon 57) (by decide +kernel) sol

private theorem c52570 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [778,700,692,777] :=
  geometric cleanOptions good_p0_5 index indexed [778,700,692,777] (.polygon 159) (by decide +kernel) sol

private theorem c52584 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [778,700,692,697] :=
  geometric cleanOptions good_p0_5 index indexed [778,700,692,697] (.polygon 205) (by decide +kernel) sol

private theorem c52777 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [778,700,6,97] :=
  geometric cleanOptions good_p0_5 index indexed [778,700,6,97] (.polygon 3) (by decide +kernel) sol

private theorem c52779 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,100,6,189] :=
  geometric cleanOptions good_p0_5 index indexed [700,100,6,189] (.polygon 7) (by decide +kernel) sol

private theorem c53786 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,190,0,189] :=
  geometric cleanOptions good_p0_5 index indexed [700,190,0,189] (.polygon 153) (by decide +kernel) sol

private theorem c53834 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,190,2,97] :=
  geometric cleanOptions good_p0_5 index indexed [700,190,2,97] (.polygon 3) (by decide +kernel) sol

private theorem c53836 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,694,104,2,195] :=
  geometric cleanOptions good_p0_5 index indexed [700,694,104,2,195] (.polygon 159) (by decide +kernel) sol

private theorem c73069 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [696,102,0,101] :=
  geometric cleanOptions good_p0_5 index indexed [696,102,0,101] (.polygon 7) (by decide +kernel) sol

private theorem c74144 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,104,2,189] :=
  geometric cleanOptions good_p0_5 index indexed [692,104,2,189] (.polygon 7) (by decide +kernel) sol

private theorem c436292 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [96] :=
  single_clause (excludes48 sol)

private theorem c436299 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [188] :=
  single_clause (excludes94 sol)

private theorem c436321 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [776] :=
  single_clause (excludes388 sol)

private theorem c436344 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [0,98] :=
by
  apply Classical.byContradiction
  intro no
  have t0 : ¬ BitRup.Lit (mask ids).testBit 0 := fun h => no ⟨0, by decide, h⟩
  have t98 : ¬ BitRup.Lit (mask ids).testBit 98 := fun h => no ⟨98, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t5 : ¬ BitRup.Lit (mask ids).testBit 5 := opposite (k := 4) ((keep (discard t0 empty)) (c31 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((keep (discard t0 empty)) (c33 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t98 (discard t0 (discard t189 empty)))) (c47388 sol))
  have t695 : ¬ BitRup.Lit (mask ids).testBit 695 := opposite (k := 694) ((keep (discard t98 (discard t0 (discard t777 empty)))) (c47518 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t98 (discard t0 (discard t777 empty)))) (c47737 sol))
  have t693 : ¬ BitRup.Lit (mask ids).testBit 693 := opposite (k := 692) ((keep (discard t98 (discard t0 (discard t97 empty)))) (c48855 sol))
  exact (discard t5 (discard t7 (discard t693 (discard t695 (discard t697 (discard t699 empty)))))) (c13 sol)

private theorem c436345 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [0,102] :=
by
  apply Classical.byContradiction
  intro no
  have t0 : ¬ BitRup.Lit (mask ids).testBit 0 := fun h => no ⟨0, by decide, h⟩
  have t102 : ¬ BitRup.Lit (mask ids).testBit 102 := fun h => no ⟨102, by decide, h⟩
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t5 : ¬ BitRup.Lit (mask ids).testBit 5 := opposite (k := 4) ((keep (discard t0 empty)) (c31 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((keep (discard t0 empty)) (c33 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((keep (discard t0 empty)) (c36 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((keep (discard t0 empty)) (c40 sol))
  have t101 : ¬ BitRup.Lit (mask ids).testBit 101 := opposite (k := 100) ((keep (discard t0 empty)) (c18602 sol))
  have t695 : ¬ BitRup.Lit (mask ids).testBit 695 := opposite (k := 694) ((keep (discard t102 (discard t0 (discard t777 empty)))) (c47563 sol))
  have t703 : ¬ BitRup.Lit (mask ids).testBit 703 := opposite (k := 702) ((keep (discard t102 (discard t0 (discard t777 empty)))) (c47564 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t102 (discard t0 (discard t777 empty)))) (c47771 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t102 (discard t0 (discard t101 empty)))) (c73069 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((keep (discard t102 empty)) (c915 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((keep (discard t102 empty)) (c919 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((keep (discard t102 empty)) (c1863 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((keep (discard t102 empty)) (c1869 sol))
  have t778 : ¬ BitRup.Lit (mask ids).testBit 778 := opposite (k := 779) ((discard t105 (discard t107 (discard t193 (discard t195 (discard t777 (keep empty)))))) (c17 sol))
  have t692 : ¬ BitRup.Lit (mask ids).testBit 692 := opposite (k := 693) ((discard t5 (discard t7 (keep (discard t695 (discard t697 (discard t699 empty)))))) (c13 sol))
  have t700 : ¬ BitRup.Lit (mask ids).testBit 700 := opposite (k := 701) ((discard t9 (discard t11 (discard t697 (discard t699 (keep (discard t703 empty)))))) (c14 sol))
  exact (discard t778 (discard t700 (discard t692 (discard t697 empty)))) (c52584 sol)

private theorem c436346 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [0,104] :=
by
  apply Classical.byContradiction
  intro no
  have t0 : ¬ BitRup.Lit (mask ids).testBit 0 := fun h => no ⟨0, by decide, h⟩
  have t104 : ¬ BitRup.Lit (mask ids).testBit 104 := fun h => no ⟨104, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((keep (discard t0 empty)) (c36 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((keep (discard t0 empty)) (c40 sol))
  have t101 : ¬ BitRup.Lit (mask ids).testBit 101 := opposite (k := 100) ((keep (discard t0 empty)) (c18602 sol))
  have t103 : ¬ BitRup.Lit (mask ids).testBit 103 := opposite (k := 102) ((discard t0 (keep empty)) (c436345 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((keep (discard t104 empty)) (c1864 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((keep (discard t104 empty)) (c1870 sol))
  have t190 : ¬ BitRup.Lit (mask ids).testBit 190 := opposite (k := 191) ((discard t101 (discard t103 (discard t189 (keep (discard t193 (discard t195 empty)))))) (c4 sol))
  have t701 : ¬ BitRup.Lit (mask ids).testBit 701 := opposite (k := 700) ((keep (discard t190 (discard t0 (discard t189 empty)))) (c53786 sol))
  have t703 : ¬ BitRup.Lit (mask ids).testBit 703 := opposite (k := 702) ((keep (discard t190 (discard t0 (discard t777 empty)))) (c47519 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t190 (discard t0 (discard t777 empty)))) (c47734 sol))
  have t696 : ¬ BitRup.Lit (mask ids).testBit 696 := opposite (k := 697) ((discard t9 (discard t11 (keep (discard t699 (discard t701 (discard t703 empty)))))) (c14 sol))
  exact (discard t696 (discard t190 (discard t0 (discard t97 empty)))) (c47385 sol)

private theorem c436347 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [0,106] :=
by
  apply Classical.byContradiction
  intro no
  have t0 : ¬ BitRup.Lit (mask ids).testBit 0 := fun h => no ⟨0, by decide, h⟩
  have t106 : ¬ BitRup.Lit (mask ids).testBit 106 := fun h => no ⟨106, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((keep (discard t0 empty)) (c36 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((keep (discard t0 empty)) (c40 sol))
  have t101 : ¬ BitRup.Lit (mask ids).testBit 101 := opposite (k := 100) ((keep (discard t0 empty)) (c18602 sol))
  have t103 : ¬ BitRup.Lit (mask ids).testBit 103 := opposite (k := 102) ((discard t0 (keep empty)) (c436345 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((keep (discard t106 empty)) (c1865 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((keep (discard t106 empty)) (c1871 sol))
  have t190 : ¬ BitRup.Lit (mask ids).testBit 190 := opposite (k := 191) ((discard t101 (discard t103 (discard t189 (keep (discard t193 (discard t195 empty)))))) (c4 sol))
  have t701 : ¬ BitRup.Lit (mask ids).testBit 701 := opposite (k := 700) ((keep (discard t190 (discard t0 (discard t189 empty)))) (c53786 sol))
  have t703 : ¬ BitRup.Lit (mask ids).testBit 703 := opposite (k := 702) ((keep (discard t190 (discard t0 (discard t777 empty)))) (c47519 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t190 (discard t0 (discard t777 empty)))) (c47734 sol))
  have t696 : ¬ BitRup.Lit (mask ids).testBit 696 := opposite (k := 697) ((discard t9 (discard t11 (keep (discard t699 (discard t701 (discard t703 empty)))))) (c14 sol))
  exact (discard t696 (discard t190 (discard t0 (discard t97 empty)))) (c47385 sol)

private theorem c436348 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [0] :=
by
  apply Classical.byContradiction
  intro no
  have t0 : ¬ BitRup.Lit (mask ids).testBit 0 := fun h => no ⟨0, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t101 : ¬ BitRup.Lit (mask ids).testBit 101 := opposite (k := 100) ((keep (discard t0 empty)) (c18602 sol))
  have t99 : ¬ BitRup.Lit (mask ids).testBit 99 := opposite (k := 98) ((discard t0 (keep empty)) (c436344 sol))
  have t103 : ¬ BitRup.Lit (mask ids).testBit 103 := opposite (k := 102) ((discard t0 (keep empty)) (c436345 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((discard t0 (keep empty)) (c436346 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((discard t0 (keep empty)) (c436347 sol))
  exact (discard t97 (discard t99 (discard t101 (discard t103 (discard t105 (discard t107 empty)))))) (c2 sol)

private theorem c436510 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,8] :=
by
  apply Classical.byContradiction
  intro no
  have t692 : ¬ BitRup.Lit (mask ids).testBit 692 := fun h => no ⟨692, by decide, h⟩
  have t8 : ¬ BitRup.Lit (mask ids).testBit 8 := fun h => no ⟨8, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((discard t692 (keep empty)) (c21773 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((discard t692 (keep (discard t8 (discard t189 empty)))) (c48038 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((discard t692 (keep (discard t8 (discard t97 empty)))) (c51220 sol))
  have t99 : ¬ BitRup.Lit (mask ids).testBit 99 := opposite (k := 98) ((discard t692 (keep (discard t8 (discard t189 empty)))) (c51245 sol))
  have t101 : ¬ BitRup.Lit (mask ids).testBit 101 := opposite (k := 100) ((discard t692 (keep (discard t8 (discard t97 empty)))) (c52503 sol))
  have t779 : ¬ BitRup.Lit (mask ids).testBit 779 := opposite (k := 778) ((keep (discard t692 (discard t8 (discard t189 empty)))) (c52505 sol))
  have t102 : ¬ BitRup.Lit (mask ids).testBit 102 := opposite (k := 103) ((discard t97 (discard t99 (discard t101 (keep (discard t105 (discard t107 empty)))))) (c2 sol))
  have t192 : ¬ BitRup.Lit (mask ids).testBit 192 := opposite (k := 193) ((discard t105 (discard t107 (keep (discard t195 (discard t777 (discard t779 empty)))))) (c17 sol))
  exact (discard t192 (discard t102 empty)) (c1863 sol)

private theorem c436511 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,98] :=
by
  apply Classical.byContradiction
  intro no
  have t692 : ¬ BitRup.Lit (mask ids).testBit 692 := fun h => no ⟨692, by decide, h⟩
  have t98 : ¬ BitRup.Lit (mask ids).testBit 98 := fun h => no ⟨98, by decide, h⟩
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t1 : ¬ BitRup.Lit (mask ids).testBit 1 := opposite (k := 0) ((keep empty) (c436348 sol))
  have t5 : ¬ BitRup.Lit (mask ids).testBit 5 := opposite (k := 4) ((discard t692 (keep empty)) (c10623 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((discard t692 (keep empty)) (c10624 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((discard t692 (discard t98 (keep (discard t777 empty)))) (c47348 sol))
  have t3 : ¬ BitRup.Lit (mask ids).testBit 3 := opposite (k := 2) ((discard t692 (discard t98 (keep (discard t189 empty)))) (c48147 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((discard t692 (discard t98 (keep (discard t189 empty)))) (c51245 sol))
  exact (discard t1 (discard t3 (discard t5 (discard t7 (discard t9 (discard t11 empty)))))) (c0 sol)

private theorem c436512 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,100] :=
by
  apply Classical.byContradiction
  intro no
  have t692 : ¬ BitRup.Lit (mask ids).testBit 692 := fun h => no ⟨692, by decide, h⟩
  have t100 : ¬ BitRup.Lit (mask ids).testBit 100 := fun h => no ⟨100, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t692 empty)) (c10632 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t692 empty)) (c10638 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((discard t692 (keep empty)) (c21773 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((discard t692 (discard t100 (keep (discard t97 empty)))) (c52503 sol))
  have t701 : ¬ BitRup.Lit (mask ids).testBit 701 := opposite (k := 700) ((keep (discard t692 (discard t100 (discard t697 empty)))) (c52553 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((keep (discard t100 empty)) (c914 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((keep (discard t100 empty)) (c1862 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((keep (discard t100 empty)) (c1868 sol))
  have t778 : ¬ BitRup.Lit (mask ids).testBit 778 := opposite (k := 779) ((discard t105 (discard t107 (discard t193 (discard t195 (discard t777 (keep empty)))))) (c17 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((discard t778 (discard t692 (keep (discard t97 empty)))) (c47331 sol))
  have t703 : ¬ BitRup.Lit (mask ids).testBit 703 := opposite (k := 702) ((discard t778 (keep (discard t692 (discard t189 empty)))) (c48171 sol))
  exact (discard t9 (discard t11 (discard t697 (discard t699 (discard t701 (discard t703 empty)))))) (c14 sol)

private theorem c436513 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,102] :=
by
  apply Classical.byContradiction
  intro no
  have t692 : ¬ BitRup.Lit (mask ids).testBit 692 := fun h => no ⟨692, by decide, h⟩
  have t102 : ¬ BitRup.Lit (mask ids).testBit 102 := fun h => no ⟨102, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((keep (discard t692 empty)) (c10632 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((keep (discard t692 empty)) (c10638 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((discard t692 (keep empty)) (c21773 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((discard t692 (keep empty)) (c436510 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((keep (discard t102 empty)) (c915 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((keep (discard t102 empty)) (c1863 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((keep (discard t102 empty)) (c1869 sol))
  have t778 : ¬ BitRup.Lit (mask ids).testBit 778 := opposite (k := 779) ((discard t105 (discard t107 (discard t193 (discard t195 (discard t777 (keep empty)))))) (c17 sol))
  have t701 : ¬ BitRup.Lit (mask ids).testBit 701 := opposite (k := 700) ((discard t778 (keep (discard t692 (discard t777 empty)))) (c52570 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((discard t778 (discard t692 (keep (discard t97 empty)))) (c47331 sol))
  have t703 : ¬ BitRup.Lit (mask ids).testBit 703 := opposite (k := 702) ((discard t778 (keep (discard t692 (discard t189 empty)))) (c48171 sol))
  exact (discard t9 (discard t11 (discard t697 (discard t699 (discard t701 (discard t703 empty)))))) (c14 sol)

private theorem c436514 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692,104] :=
by
  apply Classical.byContradiction
  intro no
  have t692 : ¬ BitRup.Lit (mask ids).testBit 692 := fun h => no ⟨692, by decide, h⟩
  have t104 : ¬ BitRup.Lit (mask ids).testBit 104 := fun h => no ⟨104, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t1 : ¬ BitRup.Lit (mask ids).testBit 1 := opposite (k := 0) ((keep empty) (c436348 sol))
  have t5 : ¬ BitRup.Lit (mask ids).testBit 5 := opposite (k := 4) ((discard t692 (keep empty)) (c10623 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((discard t692 (keep empty)) (c10624 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((discard t692 (discard t104 (keep (discard t189 empty)))) (c48038 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((discard t692 (discard t104 (keep (discard t97 empty)))) (c52457 sol))
  have t3 : ¬ BitRup.Lit (mask ids).testBit 3 := opposite (k := 2) ((discard t692 (discard t104 (keep (discard t189 empty)))) (c74144 sol))
  exact (discard t1 (discard t3 (discard t5 (discard t7 (discard t9 (discard t11 empty)))))) (c0 sol)

private theorem c436515 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [692] :=
by
  apply Classical.byContradiction
  intro no
  have t692 : ¬ BitRup.Lit (mask ids).testBit 692 := fun h => no ⟨692, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((discard t692 (keep empty)) (c21773 sol))
  have t99 : ¬ BitRup.Lit (mask ids).testBit 99 := opposite (k := 98) ((discard t692 (keep empty)) (c436511 sol))
  have t101 : ¬ BitRup.Lit (mask ids).testBit 101 := opposite (k := 100) ((discard t692 (keep empty)) (c436512 sol))
  have t103 : ¬ BitRup.Lit (mask ids).testBit 103 := opposite (k := 102) ((discard t692 (keep empty)) (c436513 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((discard t692 (keep empty)) (c436514 sol))
  exact (discard t97 (discard t99 (discard t101 (discard t103 (discard t105 (discard t107 empty)))))) (c2 sol)

private theorem c436516 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,2] :=
by
  apply Classical.byContradiction
  intro no
  have t700 : ¬ BitRup.Lit (mask ids).testBit 700 := fun h => no ⟨700, by decide, h⟩
  have t2 : ¬ BitRup.Lit (mask ids).testBit 2 := fun h => no ⟨2, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t693 : ¬ BitRup.Lit (mask ids).testBit 693 := opposite (k := 692) ((keep empty) (c436515 sol))
  have t697 : ¬ BitRup.Lit (mask ids).testBit 697 := opposite (k := 696) ((discard t700 (keep empty)) (c10643 sol))
  have t699 : ¬ BitRup.Lit (mask ids).testBit 699 := opposite (k := 698) ((discard t700 (keep empty)) (c10644 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((discard t700 (keep empty)) (c24798 sol))
  have t103 : ¬ BitRup.Lit (mask ids).testBit 103 := opposite (k := 102) ((discard t700 (keep (discard t2 (discard t189 empty)))) (c49946 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((discard t700 (keep (discard t2 (discard t97 empty)))) (c49979 sol))
  have t191 : ¬ BitRup.Lit (mask ids).testBit 191 := opposite (k := 190) ((discard t700 (keep (discard t2 (discard t97 empty)))) (c53834 sol))
  have t5 : ¬ BitRup.Lit (mask ids).testBit 5 := opposite (k := 4) ((keep (discard t2 empty)) (c32 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((keep (discard t2 empty)) (c34 sol))
  have t100 : ¬ BitRup.Lit (mask ids).testBit 100 := opposite (k := 101) ((keep (discard t103 (discard t189 (discard t191 (discard t193 (discard t195 empty)))))) (c4 sol))
  have t694 : ¬ BitRup.Lit (mask ids).testBit 694 := opposite (k := 695) ((discard t5 (discard t7 (discard t693 (keep (discard t697 (discard t699 empty)))))) (c13 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((discard t700 (discard t694 (keep (discard t2 (discard t195 empty))))) (c53836 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((keep (discard t100 empty)) (c918 sol))
  have t779 : ¬ BitRup.Lit (mask ids).testBit 779 := opposite (k := 778) ((keep (discard t700 (discard t694 (discard t97 empty)))) (c49962 sol))
  exact (discard t105 (discard t107 (discard t193 (discard t195 (discard t777 (discard t779 empty)))))) (c17 sol)

private theorem c436517 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,6] :=
by
  apply Classical.byContradiction
  intro no
  have t700 : ¬ BitRup.Lit (mask ids).testBit 700 := fun h => no ⟨700, by decide, h⟩
  have t6 : ¬ BitRup.Lit (mask ids).testBit 6 := fun h => no ⟨6, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((discard t700 (keep empty)) (c24798 sol))
  have t191 : ¬ BitRup.Lit (mask ids).testBit 191 := opposite (k := 190) ((discard t700 (keep (discard t6 (discard t97 empty)))) (c49526 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((discard t700 (keep (discard t6 (discard t777 empty)))) (c49527 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((discard t700 (keep (discard t6 (discard t97 empty)))) (c50060 sol))
  have t779 : ¬ BitRup.Lit (mask ids).testBit 779 := opposite (k := 778) ((keep (discard t700 (discard t6 (discard t97 empty)))) (c52777 sol))
  have t101 : ¬ BitRup.Lit (mask ids).testBit 101 := opposite (k := 100) ((discard t700 (keep (discard t6 (discard t189 empty)))) (c52779 sol))
  have t102 : ¬ BitRup.Lit (mask ids).testBit 102 := opposite (k := 103) ((discard t101 (keep (discard t189 (discard t191 (discard t193 (discard t195 empty)))))) (c4 sol))
  have t104 : ¬ BitRup.Lit (mask ids).testBit 104 := opposite (k := 105) ((keep (discard t107 (discard t193 (discard t195 (discard t777 (discard t779 empty)))))) (c17 sol))
  exact (discard t104 (discard t102 empty)) (c915 sol)

private theorem c436520 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,100] :=
by
  apply Classical.byContradiction
  intro no
  have t700 : ¬ BitRup.Lit (mask ids).testBit 700 := fun h => no ⟨700, by decide, h⟩
  have t100 : ¬ BitRup.Lit (mask ids).testBit 100 := fun h => no ⟨100, by decide, h⟩
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t1 : ¬ BitRup.Lit (mask ids).testBit 1 := opposite (k := 0) ((keep empty) (c436348 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((discard t700 (keep empty)) (c10641 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((discard t700 (keep empty)) (c10642 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((discard t700 (keep empty)) (c24798 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((discard t700 (discard t100 (keep (discard t189 empty)))) (c52779 sol))
  have t3 : ¬ BitRup.Lit (mask ids).testBit 3 := opposite (k := 2) ((discard t700 (keep empty)) (c436516 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((keep (discard t100 empty)) (c914 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((keep (discard t100 empty)) (c918 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((keep (discard t100 empty)) (c1868 sol))
  have t778 : ¬ BitRup.Lit (mask ids).testBit 778 := opposite (k := 779) ((discard t105 (discard t107 (discard t193 (discard t195 (discard t777 (keep empty)))))) (c17 sol))
  have t4 : ¬ BitRup.Lit (mask ids).testBit 4 := opposite (k := 5) ((discard t1 (discard t3 (keep (discard t7 (discard t9 (discard t11 empty)))))) (c0 sol))
  exact (discard t778 (discard t700 (discard t4 (discard t189 empty)))) (c47296 sol)

private theorem c436521 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,102] :=
by
  apply Classical.byContradiction
  intro no
  have t700 : ¬ BitRup.Lit (mask ids).testBit 700 := fun h => no ⟨700, by decide, h⟩
  have t102 : ¬ BitRup.Lit (mask ids).testBit 102 := fun h => no ⟨102, by decide, h⟩
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t1 : ¬ BitRup.Lit (mask ids).testBit 1 := opposite (k := 0) ((keep empty) (c436348 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((discard t700 (keep empty)) (c10641 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((discard t700 (keep empty)) (c10642 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((discard t700 (keep empty)) (c24798 sol))
  have t3 : ¬ BitRup.Lit (mask ids).testBit 3 := opposite (k := 2) ((discard t700 (discard t102 (keep (discard t189 empty)))) (c49946 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((discard t700 (keep empty)) (c436517 sol))
  have t105 : ¬ BitRup.Lit (mask ids).testBit 105 := opposite (k := 104) ((keep (discard t102 empty)) (c915 sol))
  have t107 : ¬ BitRup.Lit (mask ids).testBit 107 := opposite (k := 106) ((keep (discard t102 empty)) (c919 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((keep (discard t102 empty)) (c1869 sol))
  have t778 : ¬ BitRup.Lit (mask ids).testBit 778 := opposite (k := 779) ((discard t105 (discard t107 (discard t193 (discard t195 (discard t777 (keep empty)))))) (c17 sol))
  have t4 : ¬ BitRup.Lit (mask ids).testBit 4 := opposite (k := 5) ((discard t1 (discard t3 (keep (discard t7 (discard t9 (discard t11 empty)))))) (c0 sol))
  exact (discard t778 (discard t700 (discard t4 (discard t189 empty)))) (c47296 sol)

private theorem c436522 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,190] :=
by
  apply Classical.byContradiction
  intro no
  have t700 : ¬ BitRup.Lit (mask ids).testBit 700 := fun h => no ⟨700, by decide, h⟩
  have t190 : ¬ BitRup.Lit (mask ids).testBit 190 := fun h => no ⟨190, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t777 : ¬ BitRup.Lit (mask ids).testBit 777 := opposite (k := 776) ((keep empty) (c436321 sol))
  have t1 : ¬ BitRup.Lit (mask ids).testBit 1 := opposite (k := 0) ((keep empty) (c436348 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((discard t700 (keep empty)) (c10641 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((discard t700 (keep empty)) (c10642 sol))
  have t5 : ¬ BitRup.Lit (mask ids).testBit 5 := opposite (k := 4) ((discard t700 (discard t190 (keep (discard t777 empty)))) (c47310 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((discard t700 (discard t190 (keep (discard t97 empty)))) (c49526 sol))
  have t3 : ¬ BitRup.Lit (mask ids).testBit 3 := opposite (k := 2) ((discard t700 (discard t190 (keep (discard t97 empty)))) (c53834 sol))
  exact (discard t1 (discard t3 (discard t5 (discard t7 (discard t9 (discard t11 empty)))))) (c0 sol)

private theorem c436523 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700,194] :=
by
  apply Classical.byContradiction
  intro no
  have t700 : ¬ BitRup.Lit (mask ids).testBit 700 := fun h => no ⟨700, by decide, h⟩
  have t194 : ¬ BitRup.Lit (mask ids).testBit 194 := fun h => no ⟨194, by decide, h⟩
  have t97 : ¬ BitRup.Lit (mask ids).testBit 97 := opposite (k := 96) ((keep empty) (c436292 sol))
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t1 : ¬ BitRup.Lit (mask ids).testBit 1 := opposite (k := 0) ((keep empty) (c436348 sol))
  have t9 : ¬ BitRup.Lit (mask ids).testBit 9 := opposite (k := 8) ((discard t700 (keep empty)) (c10641 sol))
  have t11 : ¬ BitRup.Lit (mask ids).testBit 11 := opposite (k := 10) ((discard t700 (keep empty)) (c10642 sol))
  have t3 : ¬ BitRup.Lit (mask ids).testBit 3 := opposite (k := 2) ((discard t700 (discard t194 (keep (discard t97 empty)))) (c49979 sol))
  have t5 : ¬ BitRup.Lit (mask ids).testBit 5 := opposite (k := 4) ((discard t700 (discard t194 (keep (discard t189 empty)))) (c50032 sol))
  have t7 : ¬ BitRup.Lit (mask ids).testBit 7 := opposite (k := 6) ((discard t700 (discard t194 (keep (discard t97 empty)))) (c50060 sol))
  exact (discard t1 (discard t3 (discard t5 (discard t7 (discard t9 (discard t11 empty)))))) (c0 sol)

private theorem c436524 {ids : List Nat} (sol : ids ∈ fullSolutions problem) :
    Satisfies (mask ids).testBit [700] :=
by
  apply Classical.byContradiction
  intro no
  have t700 : ¬ BitRup.Lit (mask ids).testBit 700 := fun h => no ⟨700, by decide, h⟩
  have t189 : ¬ BitRup.Lit (mask ids).testBit 189 := opposite (k := 188) ((keep empty) (c436299 sol))
  have t193 : ¬ BitRup.Lit (mask ids).testBit 193 := opposite (k := 192) ((discard t700 (keep empty)) (c24798 sol))
  have t101 : ¬ BitRup.Lit (mask ids).testBit 101 := opposite (k := 100) ((discard t700 (keep empty)) (c436520 sol))
  have t103 : ¬ BitRup.Lit (mask ids).testBit 103 := opposite (k := 102) ((discard t700 (keep empty)) (c436521 sol))
  have t191 : ¬ BitRup.Lit (mask ids).testBit 191 := opposite (k := 190) ((discard t700 (keep empty)) (c436522 sol))
  have t195 : ¬ BitRup.Lit (mask ids).testBit 195 := opposite (k := 194) ((discard t700 (keep empty)) (c436523 sol))
  exact (discard t101 (discard t103 (discard t189 (discard t191 (discard t193 (discard t195 empty)))))) (c4 sol)

def options : List Nat := [0,346,350]
theorem excluded {ids : List Nat} (sol : ids∈fullSolutions problem) :
    ∀ i ∈ options, i ∉ ids := by
  unfold options
  apply excludes_cons (from_clause (i := 0) (c436348 sol))
  apply excludes_cons (from_clause (i := 346) (c436515 sol))
  apply excludes_cons (from_clause (i := 350) (c436524 sol))
  simp

#print axioms excluded
end Census.DeadOptions.P05.Split
