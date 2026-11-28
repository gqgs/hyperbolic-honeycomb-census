import BitRupLanes

/-! Batch independent unit inferences from several distinct learned targets
in two columns of events. Every antecedent is checked against the target
itself. Only the final conflict may use the union of forced units. -/
namespace Census.BitRup.FlatLanes
open Lanes

structure Row where
  id : Nat
  final : Nat
  hints : List Nat

def events (rows : List Row) : List (Nat × Nat) :=
  rows.flatMap fun r => r.hints.map (fun h => (r.id,h))

def unionMask (base : Nat) (r : Row) := Sparse.bits (r.hints.map (fun h => flip (h%base)))

def valid (w base stop : Nat) (r : Row) :=
  decide (r.id<stop ∧ r.final<r.id ∧ unionMask base r < 2^w) &&
    r.hints.all (fun h => decide (h/base<r.id ∧ h%base<w))

def check (w base stop : Nat) (mask : Nat → Nat) (rows : List Row) :=
  let ev := events rows
  let inputs := column w (fun e : Nat × Nat => mask (e.2/base)) ev
  let targets := column w (fun e : Nat × Nat => mask e.1) ev
  let singles := column w (fun e : Nat × Nat => 2^(e.2%base)) ev
  let conflicts := column w (fun r => mask r.final) rows
  let goals := column w (fun r => mask r.id) rows
  let flips := column w (unionMask base) rows
  rows.all (valid w base stop) &&
    decide (inputs &&& (targets ||| singles) = inputs ∧ conflicts &&& (goals ||| flips) = conflicts)

theorem check_sound (a : Nat → Bool) (mask : Nat → Nat) (w base stop : Nat)
    (bounds : ∀ j < stop, mask j < 2^w) (rows : List Row)
    (ok : check w base stop mask rows = true) :
    ∀ r ∈ rows, (∀ j < r.id, Sat a (mask j)) → Sat a (mask r.id) := by
  obtain ⟨all,packed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨input,conflict⟩ := of_decide_eq_true packed
  have safe (r : Row) (hr : r ∈ rows) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all r hr)
  have small (e : Nat × Nat) (mem : e ∈ events rows) :
      mask (e.2/base)<2^w ∧ mask e.1<2^w ∧ 2^(e.2%base)<2^w := by
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have vr := safe r hr
    obtain ⟨rid,_,_⟩ := of_decide_eq_true vr.1
    obtain ⟨lt,ub⟩ := of_decide_eq_true (List.all_eq_true.mp vr.2 k hk)
    exact ⟨bounds _ (Nat.lt_trans lt rid),bounds _ rid,Nat.pow_lt_pow_right (by decide) ub⟩
  have units := subset_columns w (events rows) (fun e => mask (e.2/base))
    (fun e => mask e.1) (fun e => 2^(e.2%base)) small input
  have finals := subset_columns w rows (fun r => mask r.final)
    (fun r => mask r.id) (unionMask base) (fun r hr => by
      obtain ⟨rid,fin,b⟩ := of_decide_eq_true (safe r hr).1
      exact ⟨bounds _ (Nat.lt_trans fin rid),bounds _ rid,b⟩) conflict
  intro r hr prior
  apply Classical.byContradiction
  intro no
  have active (h : Nat) (hh : h ∈ r.hints) : Lit a (h%base) := by
    have mem : (r.id,h) ∈ events rows :=
      List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨h,hh,rfl⟩⟩
    have lt := (of_decide_eq_true (List.all_eq_true.mp (safe r hr).2 h hh)).1
    obtain ⟨k,hk,lit⟩ := prior _ lt
    have inside := subset_bit (units _ mem) hk
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at inside
    exact inside.elim (fun old => False.elim (no ⟨k,old,lit⟩)) (fun eq => eq.symm ▸ lit)
  have fin := (of_decide_eq_true (safe r hr).1).2.1
  obtain ⟨k,hk,lit⟩ := prior _ fin
  have last := subset_bit (finals r hr) hk
  rw [Nat.testBit_or,Bool.or_eq_true] at last
  rcases last with hg | hu
  · exact no ⟨k,hg,lit⟩
  · obtain ⟨h,hh,eq⟩ := List.mem_map.mp ((Sparse.bit_mem _ _).mp hu)
    exact flipped a _ (active h hh) (eq.symm ▸ lit)

def record (radix : Nat) (entry : Nat → Nat × Nat) (i : Nat) : Row :=
  let d := entry i
  ⟨i,d.2,digits radix (d.1%256) (d.1/256)⟩

def batch (w base radix stop : Nat) (mask : Nat → Nat) (entry : Nat → Nat × Nat)
    (start count : Nat) :=
  check w base stop mask ((List.range count).map (fun k => record radix entry (start+k)))

theorem extend (a : Nat → Bool) (w base radix stop : Nat) (mask : Nat → Nat)
    (entry : Nat → Nat × Nat) (start count : Nat)
    (bounds : ∀ j < stop, mask j < 2^w) (prior : ∀ j < start, Sat a (mask j))
    (ok : batch w base radix stop mask entry start count = true) :
    ∀ j < start+count, Sat a (mask j) := by
  intro j hi
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases old : j<start
    · exact prior _ old
    · have eq : start+(j-start)=j := by omega
      have mem : record radix entry j ∈ (List.range count).map
          (fun k => record radix entry (start+k)) :=
        List.mem_map.mpr ⟨j-start,List.mem_range.mpr (by omega),by rw [eq]⟩
      exact check_sound a mask w base stop bounds _ ok _ mem
        (fun k hk => ih k hk (Nat.lt_trans hk hi))

#print axioms extend
end Census.BitRup.FlatLanes
