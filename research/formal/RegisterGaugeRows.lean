import Tables

/-! Exact checks of all 35 raw nine-bit state tables. This module uses only the finite data definitions. -/
namespace Census.RegisterGauge
set_option maxRecDepth 80000
set_option maxHeartbeats 0

/-- The 49-bit adjacency masks keep the full table computation in natural
number arithmetic. Their interpretation against the typed 32-edge list is
proved separately for every possible source, rank and destination. -/
def gate (r : Nat) (s t : Nat) : Bool :=
  let masks : Array Nat := #[282578800148737,282578787517444,281750995730689,142940817228426]
  masks[r]!.testBit (7*s+t)
def rawOrder (t : Nat) := if t < 4 then 6 else if t = 4 then 4 else 3
def rowsOK (p : Problem) := (List.range p.n).all fun x =>
  let s := slot p.tags x
  decide (s < 7) && (rawOrder s == slot p.orders x) &&
    gate 1 s (slot p.tags (slot p.s₁ x)) && gate 2 s (slot p.tags (slot p.s₂ x)) &&
    gate 3 s (slot p.tags (slot p.s₃ x))

private theorem rows_0 : rowsOK p0_0 = true := by decide +kernel
private theorem rows_1 : rowsOK p0_1 = true := by decide +kernel
private theorem rows_2 : rowsOK p0_2 = true := by decide +kernel
private theorem rows_3 : rowsOK p0_3 = true := by decide +kernel
private theorem rows_4 : rowsOK p0_4 = true := by decide +kernel
private theorem rows_5 : rowsOK p0_5 = true := by decide +kernel
private theorem rows_6 : rowsOK p1_0 = true := by decide +kernel
private theorem rows_7 : rowsOK p1_1 = true := by decide +kernel
private theorem rows_8 : rowsOK p1_2 = true := by decide +kernel
private theorem rows_9 : rowsOK p1_3 = true := by decide +kernel
private theorem rows_10 : rowsOK p1_4 = true := by decide +kernel
private theorem rows_11 : rowsOK p2_0 = true := by decide +kernel
private theorem rows_12 : rowsOK p2_1 = true := by decide +kernel
private theorem rows_13 : rowsOK p2_2 = true := by decide +kernel
private theorem rows_14 : rowsOK p2_3 = true := by decide +kernel
private theorem rows_15 : rowsOK p2_4 = true := by decide +kernel
private theorem rows_16 : rowsOK p2_5 = true := by decide +kernel
private theorem rows_17 : rowsOK p3_0 = true := by decide +kernel
private theorem rows_18 : rowsOK p3_1 = true := by decide +kernel
private theorem rows_19 : rowsOK p3_2 = true := by decide +kernel
private theorem rows_20 : rowsOK p3_3 = true := by decide +kernel
private theorem rows_21 : rowsOK p3_4 = true := by decide +kernel
private theorem rows_22 : rowsOK p3_5 = true := by decide +kernel
private theorem rows_23 : rowsOK p3_6 = true := by decide +kernel
private theorem rows_24 : rowsOK p3_7 = true := by decide +kernel
private theorem rows_25 : rowsOK p3_8 = true := by decide +kernel
private theorem rows_26 : rowsOK p3_9 = true := by decide +kernel
private theorem rows_27 : rowsOK p3_10 = true := by decide +kernel
private theorem rows_28 : rowsOK p3_11 = true := by decide +kernel
private theorem rows_29 : rowsOK p3_12 = true := by decide +kernel
private theorem rows_30 : rowsOK p3_13 = true := by decide +kernel
private theorem rows_31 : rowsOK p3_14 = true := by decide +kernel
private theorem rows_32 : rowsOK p3_15 = true := by decide +kernel
private theorem rows_33 : rowsOK p4_0 = true := by decide +kernel
private theorem rows_34 : rowsOK p5_0 = true := by decide +kernel

theorem raw_table_rows : [p0_0,p0_1,p0_2,p0_3,p0_4,p0_5,p1_0,p1_1,p1_2,p1_3,p1_4,p2_0,p2_1,p2_2,p2_3,p2_4,p2_5,p3_0,p3_1,p3_2,p3_3,p3_4,p3_5,p3_6,p3_7,p3_8,p3_9,p3_10,p3_11,p3_12,p3_13,p3_14,p3_15,p4_0,p5_0].all rowsOK = true := by
  simp only [List.all_cons,List.all_nil,rows_0,rows_1,rows_2,rows_3,rows_4,rows_5,rows_6,rows_7,rows_8,rows_9,rows_10,rows_11,rows_12,rows_13,rows_14,rows_15,rows_16,rows_17,rows_18,rows_19,rows_20,rows_21,rows_22,rows_23,rows_24,rows_25,rows_26,rows_27,rows_28,rows_29,rows_30,rows_31,rows_32,rows_33,rows_34,Bool.and_self]

end Census.RegisterGauge
