import DirectTreeUpper

namespace Census.GroupedRowTree
open DirectGeometry TrivialMask TrivialRectangle

/-- Every option in `bits` is impossible whenever the original selection contains `need`. -/
structure Exclusion where
  need : Nat
  bits : Nat
deriving Inhabited

def Sound (p : Problem) (g : Exclusion) : Prop :=
  ∀ ids, Subproblem p g.need ids → ∀ i, g.bits.testBit i = true → i ∉ ids

abbrev Omission := Nat × List Nat

def exclusionCheck (db : Nat → Rule) (n : Nat) (g : Exclusion) (xs : List Omission) : Bool :=
  (mask (xs.map Prod.fst) == g.bits) &&
    xs.all (fun x => (execute db n (2^x.1 ||| g.need) x.2).isNone)

theorem exclusion_sound {p : Problem} {db : Nat → Rule} {n : Nat}
    (rules : ∀ k<n, Valid p (db k)) {g : Exclusion} {xs : List Omission}
    (h : exclusionCheck db n g xs = true) : Sound p g := by
  intro ids sub i hi mem
  obtain ⟨bits,all⟩ := Bool.and_eq_true_iff.mp h
  rw [← beq_iff_eq.mp bits, bit_mask, decide_eq_true_eq] at hi
  obtain ⟨⟨k,tape⟩,row,rfl⟩ := List.mem_map.mp hi
  have bad := List.all_eq_true.mp all (k,tape) row
  have start : Subproblem p (2^k ||| g.need) ids := by
    refine ⟨sub.1, (below_iff _ _).mpr ?_⟩
    intro j hj
    rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using hj) with one | old
    · have eq : k=j := by simpa [Nat.testBit_two_pow] using one
      exact eq ▸ (by simpa [bit_mask] using mem)
    · exact (below_iff _ _).mp sub.2 j old
  obtain ⟨v,hv,_⟩ := execute_sound rules _ tape start
  simp [hv] at bad

/-- An inapplicable exclusion contributes zero bits. -/
def banned (groups : Nat → Exclusion) (max m : Nat) : List Nat → Nat
  | [] => 0
  | j::rest =>
    let g := groups j
    (if j<max ∧ below g.need m=true then g.bits else 0) ||| banned groups max m rest

private theorem banned_sound {p : Problem} {groups : Nat → Exclusion} {max m : Nat}
    (valid : ∀ j<max, Sound p (groups j)) (refs : List Nat) {ids : List Nat}
    (real : Subproblem p m ids) {i : Nat}
    (marked : (banned groups max m refs).testBit i=true) : i ∉ ids := by
  induction refs with
  | nil => simp [banned] at marked
  | cons j rest ih =>
    rw [banned,Nat.testBit_or,Bool.or_eq_true] at marked
    rcases marked with h | h
    · by_cases fit : j<max ∧ below (groups j).need m=true
      · rw [if_pos fit] at h
        exact valid j fit.1 ids ⟨real.1,(below_iff _ _).mpr
          (fun k hk => (below_iff _ _).mp real.2 k ((below_iff _ _).mp fit.2 k hk))⟩ i h
      · simp [fit] at h
    · exact ih h

private theorem omit_zero {p : Problem} {groups : Nat → Exclusion} {max m : Nat}
    (valid : ∀ j<max, Sound p (groups j)) (refs : List Nat) {i : Nat}
    (hit : (banned groups max m refs).testBit i=true) : count p (2^i ||| m) = 0 := by
  apply zero_of
  intro ids real
  have sub : Subproblem p m ids :=
    ⟨real.1,(below_iff _ _).mpr (fun k hk => (below_iff _ _).mp real.2 k (by simp [hk]))⟩
  have bit := (below_iff _ _).mp real.2 i (by simp)
  exact banned_sound valid refs sub hit (by simpa [bit_mask] using bit)

private theorem discard (p : Problem) (m b : Nat)
    (zero : ∀ i, b.testBit i=true → count p (2^i ||| m)=0) (row : List Nat) :
    upperSum p m row = upperSum p m (row.filter (fun i => !b.testBit i)) := by
  induction row with
  | nil => rfl
  | cons i row ih =>
    cases val : b.testBit i <;> simp [upperSum,val] at ih ⊢
    · exact ih
    · rw [zero i val, Nat.zero_add, ih]

structure Data extends DirectTreeUpper.Data where
  groups : Nat → Exclusion
  groupLimit : Nat
  refs : Nat → List Nat

def ok (p : Problem) (d : Data) (j : Nat) : Bool :=
  let v := d.node j
  if v.row = p.rows.length then DirectTreeUpper.hits d.rows v.m && (v.total==1)
  else match p.rows[v.row]? with
    | none => false
    | some r =>
      let bits := banned d.groups d.groupLimit v.m (d.refs j)
      rowEdges d.db d.limit d.node j v.m (r.filter (fun i => !bits.testBit i)) v.edges &&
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
      exact Nat.add_le_add (edge_upper (d:=d) rules prior a) (ih bs z)

theorem bound {p : Problem} {d : Data} (good : Good p) (rowEq : d.rows=p.rows.map mask)
    (rules : ∀ t<d.limit, Valid p (d.db t)) (groups : ∀ t<d.groupLimit, Sound p (d.groups t))
    {last : Nat} (steps : ∀ j, 0<j → j≤last → ok p d j=true) :
    ∀ j, 0<j → j≤last → count p (d.node j).m ≤ (d.node j).total := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro positive le
    have cert := steps j positive le
    by_cases term : (d.node j).row = p.rows.length
    · simp only [ok,if_pos term,Bool.and_eq_true,beq_iff_eq] at cert
      simpa only [cert.2] using DirectTreeUpper.hits_one good rowEq cert.1
    · cases row : p.rows[(d.node j).row]? with
      | none => simp [ok,term,row] at cert
      | some r =>
        simp only [ok,if_neg term,row,Bool.and_eq_true,beq_iff_eq] at cert
        rw [cert.2,split_count p good _ _ (List.mem_of_getElem? row)]
        change upperSum p (d.node j).m r ≤ _
        rw [discard p _ _ (fun i => omit_zero groups (d.refs j) (i:=i)) r]
        exact row_upper (d:=d) rules (fun c h1 h2 => ih c h2 h1 (Nat.le_trans (Nat.le_of_lt h2) le)) _ _ cert.1

#print axioms exclusion_sound
#print axioms bound
end Census.GroupedRowTree
