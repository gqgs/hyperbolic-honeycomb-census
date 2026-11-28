import P05C3Input

/- Original chart-3 frontier cell. Its 79 source clauses are checked against the original rows, partial involutions, or previously proved chart-2 zero bounds. The four learned clauses use kernel-checked reverse unit propagation. -/

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def row0 (i : Nat) : List Nat := (if i<41 then (if i<20 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then [12] else [18]) else (if i<3 then [108] else (if i<4 then [132] else [272]))) else (if i<7 then (if i<6 then [288] else [312]) else (if i<8 then [344] else (if i<9 then [422] else [476])))) else (if i<15 then (if i<12 then (if i<11 then [536] else [540]) else (if i<13 then [560] else (if i<14 then [568] else [700]))) else (if i<17 then (if i<16 then [824] else [932]) else (if i<18 then [960] else (if i<19 then [1004] else [358,646]))))) else (if i<30 then (if i<25 then (if i<22 then (if i<21 then [112,704] else [144,704]) else (if i<23 then [154,704] else (if i<24 then [170,704] else [178,704]))) else (if i<27 then (if i<26 then [216,704] else [546,704]) else (if i<28 then [548,704] else (if i<29 then [558,704] else [574,704])))) else (if i<35 then (if i<32 then (if i<31 then [582,704] else [174,702,704]) else (if i<33 then [554,702,704] else (if i<34 then [41,43,133,135,217,219,289,291,357,359,421,423,481,483,537,539,541,543,545,547,549,551,553,555,557,559,561,563,565,567,569,571,573,575,577,579,581,583,585,587,589,591] else [9,11,697,699,701,703]))) else (if i<38 then (if i<36 then [8,6] else (if i<37 then [10,6] else [696,6])) else (if i<39 then [698,6] else (if i<40 then [98,40,125] else [98,42,129])))))) else (if i<62 then (if i<51 then (if i<46 then (if i<43 then (if i<42 then [420,98,17] else [480,98,19]) else (if i<44 then [552,98,173] else (if i<45 then [564,98,145] else [566,98,171]))) else (if i<48 then (if i<47 then [570,98,159] else [576,98,149]) else (if i<49 then [580,98,153] else (if i<50 then [584,98,151] else [586,98,175])))) else (if i<56 then (if i<53 then (if i<52 then [588,98,155] else [590,98,179]) else (if i<54 then [124,98,41] else (if i<55 then [148,98,577] else [172,98,553]))) else (if i<59 then (if i<57 then [702,128,199] else (if i<58 then [646,152,199] else [646,356,113])) else (if i<60 then [646,556,783] else (if i<61 then [704,538,6,273] else [704,134,6,273]))))) else (if i<72 then (if i<67 then (if i<64 then (if i<63 then [782,704,6,345] else [704,198,6,933]) else (if i<65 then [124,98,40,6,313] else (if i<66 then [704,702,542,961] else [702,552,172,6,313]))) else (if i<69 then (if i<68 then [704,158,6,109] else [704,290,6]) else (if i<70 then [702,576,148,6,313] else (if i<71 then [704,482,190,13] else [704,550,6,273])))) else (if i<77 then (if i<74 then (if i<73 then [704,562,6,109] else [704,190,16,477]) else (if i<75 then [704,572,6,273] else (if i<76 then [704,218,6,273] else [704,544,6,273]))) else (if i<80 then (if i<78 then [704,702,150,1005] else (if i<79 then [704,702,578,825] else [704,646,190,98,6,124])) else (if i<81 then [704,646,190,98,6,148] else (if i<82 then [704,646,190,98,6,172] else [704,646,190,98,6])))))))
end Census.P05C3Rup.P05C3Pilot

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def hint0 (i : Nat) : Input := (if i<39 then (if i<19 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then .leftBank 6 else .leftBank 0) else (if i<3 then .leftBank 9 else .leftBank 11)) else (if i<6 then (if i<5 then .leftBank 18 else .leftBank 19) else (if i<7 then .leftBank 21 else (if i<8 then .leftBank 23 else .leftBank 2)))) else (if i<14 then (if i<11 then (if i<10 then .leftBank 27 else .leftBank 28) else (if i<12 then .leftBank 29 else (if i<13 then .leftBank 30 else .leftBank 31))) else (if i<16 then (if i<15 then .leftBank 57 else .leftBank 39) else (if i<17 then .leftBank 47 else (if i<18 then .leftBank 49 else .leftBank 51))))) else (if i<29 then (if i<24 then (if i<21 then (if i<20 then .leftBank 712 else .leftBank 12472) else (if i<22 then .leftBank 74 else (if i<23 then .leftBank 12480 else .leftBank 12483))) else (if i<26 then (if i<25 then .leftBank 12484 else .leftBank 75) else (if i<27 then .leftBank 12481 else (if i<28 then .leftBank 12476 else .leftBank 12477)))) else (if i<34 then (if i<31 then (if i<30 then .leftBank 72 else .leftBank 12478) else (if i<32 then .leftBank 17348 else (if i<33 then .leftBank 17368 else .original (.row 10)))) else (if i<36 then (if i<35 then .original (.row 14) else .original .clash) else (if i<37 then .original .clash else (if i<38 then .original .clash else .original .clash)))))) else (if i<59 then (if i<49 then (if i<44 then (if i<41 then (if i<40 then .original (.polygon 20) else .original (.polygon 22)) else (if i<42 then .original (.polygon 28) else (if i<43 then .original (.polygon 28) else .original (.polygon 28)))) else (if i<46 then (if i<45 then .original (.polygon 28) else .original (.polygon 28)) else (if i<47 then .original (.polygon 28) else (if i<48 then .original (.polygon 28) else .original (.polygon 28))))) else (if i<54 then (if i<51 then (if i<50 then .original (.polygon 28) else .original (.polygon 28)) else (if i<52 then .original (.polygon 28) else (if i<53 then .original (.polygon 28) else .original (.polygon 32)))) else (if i<56 then (if i<55 then .original (.polygon 32) else .original (.polygon 32)) else (if i<57 then .original (.polygon 40) else (if i<58 then .original (.polygon 40) else .original (.polygon 110)))))) else (if i<69 then (if i<64 then (if i<61 then (if i<60 then .original (.polygon 116) else .original (.polygon 11)) else (if i<62 then .original (.polygon 11) else (if i<63 then .original (.polygon 13) else .original (.polygon 151)))) else (if i<66 then (if i<65 then .original (.polygon 149) else .original (.polygon 163)) else (if i<67 then .original (.polygon 149) else (if i<68 then .original (.polygon 5) else .original (.polygon 77))))) else (if i<74 then (if i<71 then (if i<70 then .original (.polygon 149) else .original (.polygon 49)) else (if i<72 then .original (.polygon 11) else (if i<73 then .original (.polygon 5) else .original (.polygon 53)))) else (if i<76 then (if i<75 then .original (.polygon 11) else .original (.polygon 11)) else (if i<77 then .original (.polygon 11) else (if i<78 then .original (.polygon 165) else .original (.polygon 161))))))))
end Census.P05C3Rup.P05C3Pilot

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def step79 (i : Nat) : BitRup.Step := (if i<81 then (if i<80 then ⟨[12600,108585],64⟩ else ⟨[12600,29372,111169,71688,73738,76472,78522,142014],34⟩) else (if i<82 then ⟨[12600,29372,113193,71688,73738,76472,78522,135870],34⟩ else ⟨[12,2066,4204,6276,8464,10528,14680,16806,18908,21016,23068,25136,27192,29372,31544,33700,35776,37868,41072,43152,45210,47274,49330,51416,53794,55844,57902,59966,62022,123418,125062,127758,129222,137374,139554,143842,145958,148018,149520,152124,153818,156192,161916,163988,166060,39270,116888,119140,121388,79912,84388,86496,88616,90676,92726,94778,96832,98884,105036,107086,71688,73738,76472,78522,70335,160322,133662,157846,114816,63662,66090,100936,81962,102986],33⟩))
end Census.P05C3Rup.P05C3Pilot

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def row (i : Nat) : List Nat := row0 i
def hint (i : Nat) : Input := hint0 i
def step (i : Nat) : BitRup.Step := step79 i
end Census.P05C3Rup.P05C3Pilot

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
theorem G0n16 : Span (fun j => inputOK row hint j=true) 0 16 := span (by decide +kernel)
theorem G16n16 : Span (fun j => inputOK row hint j=true) 16 16 := span (by decide +kernel)
theorem G32n16 : Span (fun j => inputOK row hint j=true) 32 16 := span (by decide +kernel)
theorem G48n16 : Span (fun j => inputOK row hint j=true) 48 16 := span (by decide +kernel)
theorem G64n15 : Span (fun j => inputOK row hint j=true) 64 15 := span (by decide +kernel)
theorem G0n32 : Span (fun j => inputOK row hint j=true) 0 32 := join G0n16 G16n16
theorem G32n32 : Span (fun j => inputOK row hint j=true) 32 32 := join G32n16 G48n16
theorem G0n64 : Span (fun j => inputOK row hint j=true) 0 64 := join G0n32 G32n32
theorem G0n79 : Span (fun j => inputOK row hint j=true) 0 79 := join G0n64 G64n15
end Census.P05C3Rup.P05C3Pilot

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
end Census.P05C3Rup.P05C3Pilot

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
theorem R79n4 : Span (fun j => Sparse.pass row 2048 j (step j)=true) 79 4 := span (by decide +kernel)
end Census.P05C3Rup.P05C3Pilot

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
end Census.P05C3Rup.P05C3Pilot

namespace Census.P05C3Rup.P05C3Pilot
open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem proved (i : Nat) (hi : i<83) : Holds (row i) :=
  finish (base:=2048) (first:=79) (stop:=83) (step:=step)
    (fun j h => input_holds (G0n79 j (by omega) h)) R79n4 (by decide) i hi
theorem zero352x323x95x49x3 : count p0_5 (mask [352,323,95,49,3])=0 :=
  (zero_iff _).mpr (show Holds (row 82) from proved 82 (by decide))
#print axioms zero352x323x95x49x3
end Census.P05C3Rup.P05C3Pilot
