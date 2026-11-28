import ArchiveEdgeP14Data
import ArchiveEdgeGeometry
import ArchiveMatchP14

namespace Census.ArchiveEdge.P14
open Geometry EndpointRegister TrivialMask
set_option maxRecDepth 100000

private theorem present : p1_4 ∈ suppliedTables :=
  List.mem_of_getElem? (i:=10) (rfl : suppliedTables[10]?=some p1_4)

def listed (i : Fin 1070) : Entry := entries[i.val]'(by rw [size]; exact i.isLt)

theorem listed_checked (i : Fin 1070) : accepts p1_4 F pool (listed i)=true :=
  List.all_eq_true.mp accepted _ (List.getElem_mem _)

theorem original_mask (i : Fin 1070) : (listed i).mask ∈ m1_4 :=
  original ▸ (accept_sound (listed_checked i)).1

noncomputable def specimen (i : Fin 1070) : Sample p1_4 F :=
  sample present good_p1_4 (fun m hm => ArchiveMatchP14.recorded m (original ▸ hm))
    (listed_checked i) ⟨0,by decide⟩

theorem listed_increasing {i j : Fin 1070} (lt : i<j) : (listed i).key < (listed j).key := by
  have hi : i.val<(entries.map Entry.key).length := by simpa only [List.length_map,size] using i.isLt
  have hj : j.val<(entries.map Entry.key).length := by simpa only [List.length_map,size] using j.isLt
  have ord := List.pairwise_iff_getElem.mp strict i.val j.val hi hj lt
  simpa only [listed,List.getElem_map] using ord

noncomputable def ambientClass (i : Fin 1070) : Classes := Quotient.mk ambient (specimen i).tiling

theorem distinct : Function.Injective ambientClass := by
  intro i j same
  have eq := congruent_keys frame (specimen i) (specimen j) (Quotient.exact same)
  change (listed i).key=(listed j).key at eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((listed_increasing h).ne eq)
  · exact h
  · exact False.elim ((listed_increasing h).ne eq.symm)

theorem lower : Nonempty (Fin 1070 ↪ Classes) := ⟨⟨_,distinct⟩⟩

#print axioms original_mask
#print axioms distinct
#print axioms lower
end Census.ArchiveEdge.P14
