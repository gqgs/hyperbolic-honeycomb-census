import ArchiveOrientationInput

namespace Census.ArchiveOrientation
open TrivialMask ArchiveOrientationInput
def Covered (p : Problem) (h : Header) (xs : List Nat) : Prop :=
  ∀ m∈xs, h.bad &&& m=0 → ∃ entry : Entry, entryOK p h entry=true ∧ mask entry.options=m

theorem block {p : Problem} {h : Header} {xs : List Nat} (es : List Entry)
    (keys : xs.filter (fun m => (h.bad &&& m)==0) = es.map (fun e => mask e.options))
    (checked : es.all (entryOK p h)=true) : Covered p h xs := by
  intro m mem zero
  have present : m∈xs.filter (fun m => (h.bad &&& m)==0) := List.mem_filter.mpr ⟨mem,by simp [zero]⟩
  obtain ⟨en,hen,endKey⟩ := List.mem_map.mp (keys ▸ present)
  exact ⟨en,List.all_eq_true.mp checked en hen,endKey⟩

theorem join {p h xs ys} (a : Covered p h xs) (b : Covered p h ys) : Covered p h (xs++ys) :=
  fun m mem => (List.mem_append.mp mem).elim (a m) (b m)

end Census.ArchiveOrientation
