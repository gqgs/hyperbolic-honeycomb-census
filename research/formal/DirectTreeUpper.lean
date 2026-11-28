import DirectGeometryCount

namespace Census.DirectTreeUpper
open TrivialMask DirectGeometry TrivialRectangle

/-- Once each compulsory row meets a required mask, at most one original
selector can extend that mask. Polygon acceptance is unnecessary here. -/
theorem at_most_one {p : Problem} (good : Good p) {m : Nat}
    (hits : ∀ r ∈ p.rows, ∃ i ∈ r, m.testBit i=true) : count p m ≤ 1 := by
  by_cases ok : rowOK p m=true
  · rw [TrivialMask.terminal p good m ok]
    unfold leaf
    cases (trace m p.rows []).any (fun ids => mask ids == m && valid p ids) <;> decide
  · have z : count p m=0 := by
      apply zero_of
      intro ids s
      exact ok (exact_of_meets good hits s.1 s.2 ▸ rowOK_of_solution good s.1)
    omega

def hits (rows : List Nat) (m : Nat) := rows.all fun r => r &&& m != 0

theorem hits_one {p : Problem} (good : Good p) {rows : List Nat} (eq : rows=p.rows.map mask)
    {m : Nat} (h : hits rows m=true) : count p m ≤ 1 := by
  apply at_most_one good
  intro r hr
  have nz : mask r &&& m ≠ 0 := bne_iff_ne.mp (List.all_eq_true.mp h (mask r) (eq ▸ List.mem_map_of_mem hr))
  apply Classical.byContradiction
  intro no
  apply nz
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i∈r
  · have off : m.testBit i=false := by
      cases b : m.testBit i with
      | false => rfl
      | true => exact (no ⟨i,a,b⟩).elim
    simp [Nat.testBit_and,bit_mask,a,off]
  · simp [Nat.testBit_and,bit_mask,a]

structure Data where
  rows : List Nat
  node : Nat → Node
  db : Nat → Rule
  limit : Nat

def ok (p : Problem) (d : Data) (j : Nat) :=
  let v := d.node j
  if v.row = p.rows.length then hits d.rows v.m && (v.total == 1)
  else match p.rows[v.row]? with
    | none => false
    | some r => rowEdges d.db d.limit d.node j v.m r v.edges &&
        (v.total == (v.edges.map (weight d.node)).sum)

private theorem edge_upper {p : Problem} {d : Data} {j m i : Nat} {b : Branch}
    (rules : ∀ t<d.limit, Valid p (d.db t))
    (prior : ∀ c, 0<c → c<j → count p (d.node c).m ≤ (d.node c).total)
    (pass : edgeOK d.db d.limit d.node j m i b=true) :
    count p (2^i ||| m) ≤ weight d.node b := by
  by_cases z : b.child=0
  · have zz : count p (2^i ||| m)=0 := by
      apply zero_of
      intro ids h
      obtain ⟨a,ha,_⟩ := execute_sound rules _ b.tape h
      simp [edgeOK,z,ha] at pass
    rw [zz]
    exact Nat.zero_le _
  · simp only [edgeOK,if_neg z,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at pass
    rw [weight,if_neg z,execute_eq rules _ _ pass.1.2 pass.2]
    exact prior b.child (Nat.zero_lt_of_ne_zero z) pass.1.1

private theorem row_upper {p : Problem} {d : Data} {j m : Nat}
    (rules : ∀ t<d.limit, Valid p (d.db t))
    (prior : ∀ c, 0<c → c<j → count p (d.node c).m ≤ (d.node c).total)
    (r : List Nat) (bs : List Branch)
    (pass : rowEdges d.db d.limit d.node j m r bs=true) :
    upperSum p m r ≤ (bs.map (weight d.node)).sum := by
  induction r generalizing bs with
  | nil => cases bs <;> first | exact Nat.le_refl _ | contradiction
  | cons i r ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨a,z⟩ := Bool.and_eq_true_iff.mp pass
      exact Nat.add_le_add (edge_upper rules prior a) (ih bs z)

theorem bound {p : Problem} {d : Data} (good : Good p) (rowEq : d.rows=p.rows.map mask)
    (rules : ∀ t<d.limit, Valid p (d.db t)) {last : Nat}
    (steps : ∀ j, 0<j → j≤last → ok p d j=true) :
    ∀ j, 0<j → j≤last → count p (d.node j).m ≤ (d.node j).total := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro positive le
    have cert := steps j positive le
    by_cases term : (d.node j).row = p.rows.length
    · simp only [ok,if_pos term,Bool.and_eq_true,beq_iff_eq] at cert
      simpa only [cert.2] using hits_one good rowEq cert.1
    · cases row : p.rows[(d.node j).row]? with
      | none => simp [ok,term,row] at cert
      | some r =>
        simp only [ok,if_neg term,row,Bool.and_eq_true,beq_iff_eq] at cert
        rw [cert.2,split_count p good _ _ (List.mem_of_getElem? row)]
        exact row_upper rules (fun c h1 h2 => ih c h2 h1 (Nat.le_trans (Nat.le_of_lt h2) le)) r _ cert.1

#print axioms bound
end Census.DirectTreeUpper
