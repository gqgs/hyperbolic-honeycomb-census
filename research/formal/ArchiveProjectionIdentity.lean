import CoverageColumns

/-! Direct positional membership in the named list for the identity flag map.
The arithmetic checker reads the selected target options only. -/
namespace Census.ArchiveProjection.Identity
open TrivialPositive TrivialMask

structure Record where
  position : Nat
  selected : List Nat

def test (c : Columns) : List Nat → List Record → Bool
  | [], [] => true
  | m::ms, row::rows =>
    (mask row.selected == m) && row.selected.all (fun i => (c i).testBit row.position) && test c ms rows
  | _, _ => false

def footprint (rows : List Record) := mask (rows.map Record.position)
def Image (c : Columns) (names : List Nat) (positions : Nat) : Prop :=
  ∀ j, positions.testBit j=true → ∃ m∈names, ∀ i, m.testBit i=true → (c i).testBit j=true

theorem sound {c : Columns} {names : List Nat} {rs : List Record} (audit : test c names rs=true) :
    Image c names (footprint rs) := by
  intro j bit
  have mem : j∈rs.map Record.position := by simpa [footprint] using bit
  clear bit
  induction names generalizing rs with
  | nil => cases rs <;> simp_all [test]
  | cons m ms ih =>
    cases rs with
    | nil => simp at mem
    | cons row rows =>
      obtain ⟨⟨e,p⟩,hs⟩ := (by simpa only [test,Bool.and_eq_true,beq_iff_eq] using audit :
        (mask row.selected=m ∧ row.selected.all (fun i => (c i).testBit row.position)=true) ∧ test c ms rows=true)
      rcases List.mem_cons.mp mem with rfl|h
      · refine ⟨m,List.mem_cons_self,fun i hi => ?_⟩
        exact List.all_eq_true.mp p i (by simpa only [←e,bit_mask,decide_eq_true_eq] using hi)
      · obtain ⟨v,hv,ok⟩ := ih hs h
        exact ⟨v,List.mem_cons_of_mem _ hv,ok⟩

theorem join {c : Columns} {ms ns : List Nat} {a b : Nat}
    (l : Image c ms a) (r : Image c ns b) : Image c (ms++ns) (a ||| b) := by
  intro j h
  rcases Bool.or_eq_true_iff.mp (show (a.testBit j || b.testBit j)=true by simpa using h) with hl|hr
  · obtain ⟨m,mem,ok⟩ := l j hl
    exact ⟨m,List.mem_append_left _ mem,ok⟩
  · obtain ⟨m,mem,ok⟩ := r j hr
    exact ⟨m,List.mem_append_right _ mem,ok⟩

#print axioms sound
end Census.ArchiveProjection.Identity
