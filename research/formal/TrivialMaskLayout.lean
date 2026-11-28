import TrivialMaskLeaf

namespace Census.TrivialMask
open EndpointPartition

/-- Flags incident to each chart at x, packed in option-table order. -/
def incident (x : Nat) : List Side → Nat
  | [] => 0
  | a::as => 2 * incident x as + (a.domain.testBit x).toNat

private theorem incident_bit (x : Nat) (as : List Side) (i : Nat) :
    (incident x as).testBit i = as[i]?.any (fun a => a.domain.testBit x) := by
  induction as generalizing i with
  | nil => simp [incident]
  | cons a as ih =>
    cases i with
    | zero =>
      cases h : a.domain.testBit x <;> simp [incident,h,Nat.add_mod]
    | succ i =>
      rw [incident,Nat.testBit_succ]
      have div : (2 * incident x as + (a.domain.testBit x).toNat) / 2 = incident x as := by
        cases a.domain.testBit x <;> simp <;> omega
      rw [div,ih]
      rfl

def anchorRow (p : Problem) (anchors j : Nat) : Bool :=
  let r := p.rows[j]!
  let x := slot anchors j
  decide r.Nodup && decide (x < p.n) && (mask r == incident x p.options.toList)

def rowBlock (p : Problem) (anchors start n : Nat) : Bool :=
  (List.range' start n).all (anchorRow p anchors)

theorem block_join {p : Problem} {anchors start a b : Nat}
    (x : rowBlock p anchors start a = true) (y : rowBlock p anchors (start+a) b = true) :
    rowBlock p anchors start (a+b) = true := by
  unfold rowBlock at *
  rw [← List.range'_append_1,List.all_append,x,y]
  rfl

/-- The union check includes every chart, even self-pairings. -/
def allUsed (p : Problem) : Bool := below (2^p.options.size-1) (mask p.rows.flatten)

theorem good_checked (p : Problem) (anchors : Nat) (rows : rowBlock p anchors 0 p.rows.length = true)
    (options : allUsed p = true) : Good p := by
  have byRow (r : List Nat) (hr : r ∈ p.rows) :
      r.Nodup ∧ ∃ x < p.n, ∀ i < p.options.size, i ∈ r ↔ active p x i = true := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hr
    have hj' : j ∈ List.range' 0 p.rows.length := List.mem_range'.mpr ⟨j,hj,by simp⟩
    have checked := List.all_eq_true.mp rows j hj'
    have row : p.rows[j]! = r := by simpa [hj] using eq
    simp only [anchorRow,row,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at checked
    obtain ⟨⟨simple,bound⟩,values⟩ := checked
    refine ⟨simple,_,bound,?_⟩
    intro i hi
    have eig := congrArg (fun n : Nat => n.testBit i) values
    simp only [bit_mask,incident_bit,Array.getElem?_toList] at eig
    have someA := Array.getElem?_eq_getElem (xs := p.options) hi
    simp only [someA,Option.any_some] at eig
    simpa [active,someA] using (show decide (i ∈ r) = true ↔ p.options[i].domain.testBit (slot anchors j) = true by rw [eig])
  constructor
  · constructor
    · exact fun r hr => (byRow r hr).2
    · intro i hi
      have bit := (below_iff _ _).mp options i (by simp [Nat.testBit_two_pow_sub_one,hi])
      exact List.mem_flatten.mp (by simpa using bit)
  · exact fun r hr => (byRow r hr).1

#print axioms good_checked
end Census.TrivialMask
