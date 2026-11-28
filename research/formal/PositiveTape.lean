import PositiveSearch

/-! Numeric instructions propose chart clashes and failed polygon walks.
Sibling records occupy consecutive positions in the current row order.
The tape may contain arbitrary integers; each failure must be proved by
the underlying checked endpoint test. -/
namespace Census.PositiveSearch

structure Tape where
  width : Nat
  limbs : Array Nat

def Tape.read (t : Tape) (pos : Nat) : Nat :=
  ((t.limbs[pos / 16]?.getD 0) >>> (t.width * (pos % 16))) % (2^t.width)

private def why (code : Nat) (ids : List Nat) : Option Reason :=
  if code % 4 = 2 then some (.polygon (code / 4)) else
  if code % 4 = 3 then
    let v := code / 4
    some (.clash (ids[v / (512*32)]?.getD 0)
      (ids[v / 512 % 32]?.getD 0) (v % 512))
  else none

private theorem empty_of_bad (p : Problem) (hc : clean p = true) (rs : List (List Nat))
    (ids : List Nat) (code : Nat) (h : (why code ids).any (bad p ids) = true) :
    (selections rs ids).filter (valid p) = [] := by
  cases hr : why code ids with
  | none => simp [hr] at h
  | some r =>
    have hb : bad p ids r = true := by simpa [hr] using h
    rw [← search_eq p hc _ _ (.reject r)]
    cases rs <;> rw [search] <;> apply if_pos <;> exact hb

/-- Direct traversal shares only a numeric offset with the child. A failed
or missing hint merely spends more time on the original selection rows. -/
def runTape (p : Problem) (t : Tape) : List (List Nat) → List Nat → Nat → List (List Nat)
  | [], ids, pos =>
    if (why (t.read pos) ids).any (bad p ids) then [] else if valid p ids then [ids] else []
  | r::rs, ids, pos =>
    let code := t.read pos
    if (why code ids).any (bad p ids) then [] else
    if r.any (fun i => ids.contains i) then runTape p t rs ids pos
    else r.flatMap (fun i => runTape p t rs (i::ids) (code / 4 + r.idxOf i))

theorem runTape_eq (p : Problem) (hc : clean p = true) (t : Tape)
    (rs : List (List Nat)) (ids : List Nat) (pos : Nat) :
    runTape p t rs ids pos = (selections rs ids).filter (valid p) := by
  induction rs generalizing ids pos with
  | nil =>
    cases hh : (why (t.read pos) ids).any (bad p ids)
    · cases hv : valid p ids <;> simp [runTape,hh,selections,hv,List.filter]
    · rw [runTape,if_pos hh,empty_of_bad p hc _ _ _ hh]
  | cons r rs ih =>
    cases hh : (why (t.read pos) ids).any (bad p ids)
    · by_cases hit : r.any (fun i => ids.contains i) = true
      · simpa only [runTape,hh,Bool.false_eq_true,if_false,selections,if_pos hit] using ih ids pos
      · simp only [runTape,hh,Bool.false_eq_true,if_false,selections,if_neg hit,List.filter_flatMap,ih]
    · rw [runTape,if_pos hh,empty_of_bad p hc _ _ _ hh]

/-- Join a checked finite expansion of a row prefix to checked suffix
lists. The explicit intermediate choices avoid reducing a concrete suffix
while elaborating an equality between large searches. -/
theorem joinRows (p : Problem) (first last : List (List Nat)) (ids : List Nat)
    (choices result : List (List Nat)) (splitRows : selections first ids = choices)
    (suffixes : choices.flatMap (fun v => (selections last v).filter (valid p)) = result) :
    (selections (first ++ last) ids).filter (valid p) = result := by
  rw [selections_append,splitRows,List.filter_flatMap]
  exact suffixes

theorem joinCons (p : Problem) (last : List (List Nat)) {v : List Nat}
    {vs a b : List (List Nat)} (one : (selections last v).filter (valid p) = a)
    (more : vs.flatMap (fun u => (selections last u).filter (valid p)) = b) :
    (v::vs).flatMap (fun u => (selections last u).filter (valid p)) = a ++ b := by
  rw [List.flatMap_cons,one,more]

#print axioms runTape_eq
end Census.PositiveSearch
