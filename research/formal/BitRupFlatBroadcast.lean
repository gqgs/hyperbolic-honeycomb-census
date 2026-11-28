import BitRupFlatLanes

namespace Census.BitRup.FlatLanes
open Lanes

theorem column_append {α : Type} (w : Nat) (f : α → Nat) (xs ys : List α) :
    column w f (xs++ys) = column w f xs + (2^w)^xs.length * column w f ys := by
  induction xs with
  | nil => simp [column]
  | cons x xs ih =>
    simp only [List.cons_append,column,ih,List.length_cons,Nat.pow_succ,Nat.mul_add]
    ac_rfl

theorem column_map {α β : Type} (w : Nat) (f : β → Nat) (g : α → β) (xs : List α) :
    column w f (xs.map g) = column w (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [column,ih]

def ones (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1+b*ones b n

theorem column_const {α : Type} (w v : Nat) (xs : List α) :
    column w (fun _ => v) xs = v * ones (2^w) xs.length := by
  induction xs with
  | nil => simp [column,ones]
  | cons x xs ih =>
    simp only [column,ih,List.length_cons,ones,Nat.mul_add,Nat.mul_one]
    ac_rfl

def grouped (w : Nat) (f : Nat × Nat → Nat) : List Row → Nat
  | [] => 0
  | r::rs => column w (fun h => f (r.id,h)) r.hints +
      (2^w)^r.hints.length * grouped w f rs

theorem grouped_eq (w : Nat) (f : Nat × Nat → Nat) (rows : List Row) :
    grouped w f rows = column w f (events rows) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change _ = column w f (r.hints.map (fun h => (r.id,h)) ++ events rs)
    rw [column_append,column_map,List.length_map,grouped,ih]

def broadcast (w : Nat) (mask : Nat → Nat) : List Row → Nat
  | [] => 0
  | r::rs => mask r.id * ones (2^w) r.hints.length +
      (2^w)^r.hints.length * broadcast w mask rs

theorem broadcast_eq (w : Nat) (mask : Nat → Nat) (rows : List Row) :
    broadcast w mask rows = column w (fun e : Nat × Nat => mask e.1) (events rows) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change _ = column w _ (r.hints.map (fun h => (r.id,h)) ++ events rs)
    rw [column_append,column_map,List.length_map,broadcast,ih]
    exact congrArg (fun t => t+(2^w)^r.hints.length * column w (fun e : Nat × Nat => mask e.1) (events rs))
      (column_const w (mask r.id) r.hints).symm

def fast (w base stop : Nat) (mask : Nat → Nat) (rows : List Row) :=
  let inputs := grouped w (fun e : Nat × Nat => mask (e.2/base)) rows
  let targets := broadcast w mask rows
  let singles := grouped w (fun e : Nat × Nat => 2^(e.2%base)) rows
  let conflicts := column w (fun r => mask r.final) rows
  let goals := column w (fun r => mask r.id) rows
  let flips := column w (unionMask base) rows
  rows.all (valid w base stop) &&
    decide (inputs &&& (targets ||| singles) = inputs ∧ conflicts &&& (goals ||| flips) = conflicts)

theorem fast_eq (w base stop : Nat) (mask : Nat → Nat) (rows : List Row) :
    fast w base stop mask rows = check w base stop mask rows := by
  simp only [fast,check,grouped_eq,broadcast_eq]

def scalar (w base stop : Nat) (mask : Nat → Nat) (rows : List Row) :=
  rows.all (fun r => valid w base stop r &&
    r.hints.all (fun h => decide (mask (h/base) &&& (mask r.id ||| 2^(h%base)) = mask (h/base))) &&
    decide (mask r.final &&& (mask r.id ||| unionMask base r)=mask r.final))

def fastBatch (w base radix stop : Nat) (mask : Nat → Nat) (entry : Nat → Nat × Nat)
    (start count : Nat) :=
  fast w base stop mask ((List.range count).map (fun k => record radix entry (start+k)))

def scalarBatch (w base radix stop : Nat) (mask : Nat → Nat) (entry : Nat → Nat × Nat)
    (start count : Nat) :=
  scalar w base stop mask ((List.range count).map (fun k => record radix entry (start+k)))

#print axioms fast_eq
end Census.BitRup.FlatLanes
